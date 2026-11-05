"""Keep each statement outside the preceding proof in mdblueprint pages.

The upstream renderer splits at the first proof marker. Its remaining proof
HTML may contain further independent statements. Work on top-level HTML blocks
only, preserving the original mathematical text, links, and verification data.
"""

from __future__ import annotations

from html import escape, unescape
from html.parser import HTMLParser
import json
from pathlib import Path
import posixpath
import re
from urllib.parse import urlsplit, urlunsplit


VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link",
        "meta", "param", "source", "track", "wbr"}
RESULT = re.compile(
    r"^(?:Theorem|Proposition|Lemma|Corollary|Definition|Remark|Example|Conjecture)\b",
    re.I,
)
PROOF = re.compile(r"^Proof(?:\.|\s+of\b|$)", re.I)
QED = re.compile(r"(?:\\(?:square|qed|blacksquare)\b|[□∎]|This completes the proof\.)"
                 r"(?:\$|\\[)\]])*\s*$")
MARKER = '<!-- ABPTV: separate mathematical proofs -->'


class BlockParser(HTMLParser):
    """Locate complete top-level elements without reserializing their contents."""

    def __init__(self, source: str):
        super().__init__(convert_charrefs=False)
        self.source = source
        self.lines = [0]
        for match in re.finditer("\n", source):
            self.lines.append(match.end())
        self.stack: list[str] = []
        self.start = 0
        self.blocks: list[str] = []

    def position(self) -> int:
        line, column = self.getpos()
        return self.lines[line - 1] + column

    def handle_starttag(self, tag, attrs):
        if tag not in VOID:
            self.stack.append(tag)

    def handle_startendtag(self, tag, attrs):
        pass

    def handle_endtag(self, tag):
        if not self.stack or self.stack[-1] != tag:
            raise ValueError(f"Unbalanced mathematical HTML near </{tag}>")
        self.stack.pop()
        if not self.stack:
            end = self.source.index(">", self.position()) + 1
            self.blocks.append(self.source[self.start:end])
            self.start = end

    def split(self) -> list[str]:
        self.feed(self.source)
        self.close()
        if self.stack:
            raise ValueError("Unclosed mathematical HTML element")
        if self.start < len(self.source):
            self.blocks.append(self.source[self.start:])
        return self.blocks


def plain(html: str) -> str:
    return unescape(re.sub(r"<[^>]+>", "", html)).strip()


def block_label(block: str) -> tuple[str, str]:
    """Only a leading heading or emphasized label denotes a new result."""
    heading = re.match(r"\s*<h([1-6])(?:\s[^>]*)?>(.*?)</h\1>", block, re.S)
    if heading:
        return "heading", plain(heading[2])
    label = re.match(r"\s*<p(?:\s[^>]*)?>\s*<(strong|em)>(.*?)</\1>", block, re.S)
    if label:
        return "label", plain(label[2])
    paragraph = re.match(r"\s*<p(?:\s[^>]*)?>(.*?)</p>", block, re.S)
    if paragraph and PROOF.match(plain(paragraph[1])):
        return "proof", plain(paragraph[1])
    return "", ""


def separate_proofs(body: str, proof: str | None) -> str:
    """Fold individual proofs, never later statements or subsequent remarks.

    Explicit end-of-proof marks end a proof. A new top-level labelled result
    also ends the preceding proof. Subheadings inside an unfinished argument
    stay within that proof; quoted or nested lemmas are not promoted.
    """
    if MARKER in body:
        return body
    source = body
    if proof:
        proof_blocks = [block for block in BlockParser(proof).split() if plain(block)]
        # Upstream may remove a `## Proof` heading while retaining the
        # following emphasized Proof label. Do not create an empty proof.
        labelled = proof_blocks and PROOF.match(block_label(proof_blocks[0])[1])
        source += "\n" + ("" if labelled else "<p><strong>Proof.</strong></p>\n") + proof
    blocks = BlockParser(source).split()
    result: list[str] = [MARKER]
    in_proof = False
    for index, block in enumerate(blocks):
        kind, label = block_label(block)
        starts_proof = bool(PROOF.match(label))
        starts_result = bool(RESULT.match(label))
        # A section title immediately preceding a new statement belongs with
        # that statement, not inside the preceding proof.
        if kind == "heading" and not starts_proof:
            following = next((b for b in blocks[index + 1:] if plain(b)), "")
            starts_result = starts_result or bool(RESULT.match(block_label(following)[1]))
        if in_proof and (starts_proof or starts_result):
            result.append("\n</div></details>\n")
            in_proof = False
        if starts_proof:
            result.append('\n<details class="proof-details"><summary>Proof</summary>'
                          '<div class="proof-body">\n')
            in_proof = True
        result.append(block)
        if in_proof and block.lstrip().startswith("<p") and QED.search(plain(block)):
            result.append("\n</div></details>\n")
            in_proof = False
    if in_proof:
        result.append("\n</div></details>\n")
    return "".join(result)


class ContentParser(HTMLParser):
    """Find the theorem body while leaving metadata and dependency lists intact."""

    def __init__(self, source: str):
        super().__init__(convert_charrefs=False)
        self.source = source
        self.lines = [0] + [m.end() for m in re.finditer("\n", source)]
        self.depth = 0
        self.start: int | None = None
        self.spans: list[tuple[int, int]] = []

    def position(self):
        line, column = self.getpos()
        return self.lines[line - 1] + column

    def handle_starttag(self, tag, attrs):
        if tag != "div":
            return
        if self.depth:
            self.depth += 1
        elif "thm-content" in dict(attrs).get("class", "").split():
            self.start = self.position() + len(self.get_starttag_text())
            self.depth = 1

    def handle_endtag(self, tag):
        if tag == "div" and self.depth:
            self.depth -= 1
            if self.depth == 0:
                self.spans.append((self.start, self.position()))


def page_body(page: str, body: str) -> str:
    parser = ContentParser(page)
    parser.feed(page)
    parser.close()
    if len(parser.spans) != 1 or parser.depth:
        raise ValueError("Expected exactly one complete mathematical page body")
    start, end = parser.spans[0]
    return page[:start] + "\n" + body + "\n  " + page[end:]


def rebase_links(body: str, page_href: str) -> str:
    """Convert the payload's root-relative local links to page-relative links."""
    def replace(match: re.Match) -> str:
        if match[1].lower() not in {"href", "src"}:
            return match[0]
        raw = match[3]
        quote = raw[0] if raw.startswith(('"', "'")) else '"'
        value = raw[1:-1] if raw.startswith(('"', "'")) else raw
        url = urlsplit(unescape(value))
        if url.scheme or url.netloc or not url.path or url.path.startswith("/"):
            return match[0]
        target = posixpath.relpath(url.path, posixpath.dirname(page_href) or ".")
        value = urlunsplit((url.scheme, url.netloc, target, url.query, url.fragment))
        return f'{match[1]}{match[2]}{quote}{escape(value, quote=True)}{quote}'

    class Links(HTMLParser):
        def __init__(self):
            super().__init__(convert_charrefs=False)
            self.lines = [0] + [m.end() for m in re.finditer("\n", body)]
            self.changes = []

        def handle_starttag(self, tag, attrs):
            original = self.get_starttag_text()
            updated = re.sub(r'''([^\s=<>/]+)(\s*=\s*)("[^"]*"|'[^']*'|[^\s>]+)''',
                             replace, original, flags=re.I | re.S)
            if original != updated:
                line, column = self.getpos()
                start = self.lines[line - 1] + column
                self.changes.append((start, start + len(original), updated))

        def handle_startendtag(self, tag, attrs):
            self.handle_starttag(tag, attrs)

    parser = Links()
    parser.feed(body)
    parser.close()
    for start, end, updated in reversed(parser.changes):
        body = body[:start] + updated + body[end:]
    return body


def prepare_proof_sections(site: Path) -> None:
    """Prepare both full pages and graph details from the same published text."""
    updates: dict[Path, str] = {}
    for payload_path in sorted((site / "node_payloads").glob("*.json")):
        payload = json.loads(payload_path.read_text(encoding="utf-8"))
        page_path = site / payload["href"]
        if not page_path.resolve().is_relative_to(site.resolve()):
            raise ValueError(f"Mathematical page outside the site: {payload['href']}")
        page = page_path.read_text(encoding="utf-8")
        if payload.get("status") in {"proved", "formalized"}:
            cleaned = re.sub(
                r'\s*<button class="modal-trigger lean"[^>]*>[^<]*</button>',
                "", page,
            )
            if cleaned != page:
                updates[page_path] = cleaned
                page = cleaned
        body = payload.get("body_html", "")
        proof = payload.get("proof_html")
        if not body or MARKER in body:
            continue
        if not proof and not any(PROOF.match(block_label(b)[1])
                                 for b in BlockParser(body).split()):
            continue
        arranged = separate_proofs(body, proof)
        updates[page_path] = page_body(page, rebase_links(arranged, payload["href"]))
        payload["body_html"] = arranged
        payload["proof_html"] = None
        updates[payload_path] = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    # Validate every page before changing any of them.
    for path, updated in updates.items():
        path.write_text(updated, encoding="utf-8")
