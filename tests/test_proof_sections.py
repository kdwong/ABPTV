"""Independent statements must remain visible after any preceding proof."""

from html.parser import HTMLParser
import json
from pathlib import Path

import pytest

from scripts.proof_sections import (
    MARKER, page_body, prepare_proof_sections, rebase_links, separate_proofs,
)


class Visibility(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.depth = 0
        self.visible = []
        self.hidden = []
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        if tag == "details":
            self.depth += 1

    def handle_endtag(self, tag):
        if tag == "details":
            self.depth -= 1
            assert self.depth >= 0

    def handle_data(self, data):
        (self.hidden if self.depth else self.visible).append(data)


def test_later_propositions_are_not_hidden_in_the_first_proof():
    body = '<h1>Normalization</h1><p><strong>Theorem.</strong> First assertion.</p>'
    proof = (r'<p>First argument. $\square$</p>'
             '<p><strong>Lemma.</strong> Second assertion.</p>'
             '<p><strong>Proof.</strong> Second argument.</p>'
             '<p><strong>Corollary.</strong> Third assertion.</p>'
             '<p><em>Proof.</em> Third argument. ∎</p>'
             '<p>Scope of the result.</p>')
    arranged = separate_proofs(body, proof)
    view = Visibility(arranged)
    visible, hidden = ''.join(view.visible), ''.join(view.hidden)
    assert all(s in visible for s in ['First assertion', 'Second assertion',
                                     'Third assertion', 'Scope of the result'])
    assert all(s in hidden for s in ['First argument', 'Second argument', 'Third argument'])
    assert arranged.count('<details ') == 3
    assert view.depth == 0
    assert separate_proofs(arranged, None) == arranged


def test_proof_subheadings_and_nested_lemmas_stay_inside_the_argument():
    proof = ('<h2>Step 1</h2><blockquote><p><strong>Lemma.</strong> Quoted assertion.</p>'
             '</blockquote><h3>Step 2</h3><p>The argument ends. ∎</p>'
             '<h2>Proposition (Uniqueness)</h2><p>Next assertion.</p>')
    arranged = separate_proofs('<p><strong>Theorem.</strong> Assertion.</p>', proof)
    view = Visibility(arranged)
    assert 'Step 1' in ''.join(view.hidden)
    assert 'Quoted assertion' in ''.join(view.hidden)
    assert 'Step 2' in ''.join(view.hidden)
    assert 'Next assertion' in ''.join(view.visible)


def test_formulas_and_links_are_preserved_exactly():
    formula = r'<p>$$\alpha(h)=2,\quad B(e,f)&gt;0.$$</p>'
    link = '<a href="AlgebraicGroups/Tori/result.html?q=1&amp;r=2#proof">Reference</a>'
    arranged = separate_proofs('<p>The statement.</p>', formula + '<p>' + link + ' ∎</p>')
    assert formula in arranged
    assert link in arranged
    rebased = rebase_links(arranged, 'RepresentationTheory/RealCoveringGroups/result.html')
    assert 'href="../../AlgebraicGroups/Tori/result.html?q=1&amp;r=2#proof"' in rebased
    assert rebase_links('<a href="#local">A</a><a href="https://example.org/a">B</a>',
                        'Topic/page.html') == (
                            '<a href="#local">A</a><a href="https://example.org/a">B</a>')


def test_proof_heading_followed_by_proof_label_does_not_make_an_empty_proof():
    arranged = separate_proofs('<p><strong>Theorem.</strong> Assertion.</p>',
                               '<p><strong>Proof.</strong> Argument. ∎</p>')
    assert arranged.count('<details ') == 1
    assert 'Argument.' in ''.join(Visibility(arranged).hidden)


def test_link_rebasing_changes_attributes_but_not_literal_text():
    original = ('<p><code>href="local-name"</code></p>'
                '<a HREF = "Topic/target.html">Link</a>'
                "<img src='images/diagram.png' />"
                "<a title='href=\"literal\"' data-href=\"unchanged\" href=Topic/plain.html>Other</a>")
    rebased = rebase_links(original, 'Other/result.html')
    assert '<code>href="local-name"</code>' in rebased
    assert 'HREF = "../Topic/target.html"' in rebased
    assert "src='../images/diagram.png'" in rebased
    assert "title='href=\"literal\"' data-href=\"unchanged\"" in rebased
    assert 'href="../Topic/plain.html"' in rebased


def test_heading_of_the_next_result_remains_visible_without_a_qed_marker():
    arranged = separate_proofs('<p><strong>Theorem.</strong> Assertion.</p>',
                               '<p>Argument.</p><h2>Derived algebras</h2>'
                               '<p><strong>Proposition.</strong> Next assertion.</p>')
    assert 'Derived algebras' in ''.join(Visibility(arranged).visible)


def test_replace_only_mathematical_body_even_with_nested_divs():
    page = ('<header>Status proved</header><div class="theorem_thmcontent thm-content body">'
            '<p>Old</p><details><div class="proof-body">Proof</div></details></div>'
            '<section>Dependencies</section>')
    updated = page_body(page, '<p>New</p>')
    assert 'Status proved' in updated and 'Dependencies' in updated
    assert '<p>New</p>' in updated and 'Old' not in updated
    with pytest.raises(ValueError):
        page_body('<p>No theorem body</p>', '<p>New</p>')


def test_full_page_and_graph_detail_agree_and_preparation_is_idempotent(tmp_path: Path):
    payloads = tmp_path / 'node_payloads'
    payloads.mkdir()
    page = tmp_path / 'Topic' / 'result.html'
    page.parent.mkdir()
    page.write_text('<div class="thm-content body"><p>Original</p></div>', encoding='utf-8')
    payload = {'id': 'example.result', 'href': 'Topic/result.html', 'status': 'proved',
               'deps': [{'id': 'example.prerequisite'}],
               'body_html': '<p><strong>Theorem.</strong> Assertion.</p>',
               'proof_html': '<p>Argument. ∎</p><p><strong>Lemma.</strong> Later assertion.</p>'}
    record = payloads / 'example_result.json'
    record.write_text(json.dumps(payload), encoding='utf-8')
    prepare_proof_sections(tmp_path)
    after = json.loads(record.read_text(encoding='utf-8'))
    assert after['status'] == payload['status'] and after['deps'] == payload['deps']
    assert after['proof_html'] is None
    assert after['body_html'] in page.read_text(encoding='utf-8')
    assert MARKER in after['body_html']
    original_bytes = record.read_bytes(), page.read_bytes()
    prepare_proof_sections(tmp_path)
    assert (record.read_bytes(), page.read_bytes()) == original_bytes


@pytest.mark.parametrize('status', ['proved', 'formalized', 'staged', 'admitted'])
@pytest.mark.parametrize('has_proof', [False, True])
def test_status_badge_survives_completed_lean_detail_removal(
    tmp_path: Path, status: str, has_proof: bool,
):
    payloads = tmp_path / 'node_payloads'
    payloads.mkdir()
    page = tmp_path / 'result.html'
    badge = f'<span class="thm-status thm-status-{status}">{status}</span>'
    lean_button = '<button class="modal-trigger lean" data-target="lean-result">Lean</button>'
    body = '<p><strong>Theorem.</strong> The mathematical assertion.</p>'
    page.write_text(
        f'<header>{badge}{lean_button}</header><div class="thm-content">{body}</div>',
        encoding='utf-8',
    )
    payload = {
        'id': 'example.result', 'href': 'result.html', 'status': status,
        'lean_refs': [{'declaration': 'Example.result', 'repository': 'example'}],
        'body_html': body, 'proof_html': '<p>Argument. ∎</p>' if has_proof else None,
    }
    record = payloads / 'example_result.json'
    record.write_text(json.dumps(payload), encoding='utf-8')

    prepare_proof_sections(tmp_path)

    published = page.read_text(encoding='utf-8')
    after = json.loads(record.read_text(encoding='utf-8'))
    assert published.count(badge) == 1
    assert (lean_button in published) == (status not in {'proved', 'formalized'})
    assert body in published
    assert after['status'] == status
    assert after['lean_refs'] == payload['lean_refs']
    before_second_pass = record.read_bytes(), page.read_bytes()
    prepare_proof_sections(tmp_path)
    assert (record.read_bytes(), page.read_bytes()) == before_second_pass
