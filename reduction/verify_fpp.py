"""Check all published spherical FPP sources against the supplied archive."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

from inventory import BASE, ROOT, git, save_json

RECEIPT = ROOT / "reduction/verification/fpp-example"
MANIFEST = RECEIPT / "protected-sources.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_archive(path):
    comparison = json.loads((RECEIPT / "comparison.json").read_text(encoding="utf8"))
    if digest(path.read_bytes()) != comparison["archive_sha256"]:
        raise ValueError("The archive digest differs from the supplied FPP example.")
    with ZipFile(path) as archive:
        sources = {name.split("/after/", 1)[1]: digest(archive.read(name)) for name in archive.namelist()
                   if "/after/lean/" in name and name.endswith(".lean")}
    if len(sources) != 54 or any(digest(git("show", BASE + ":" + p)) != h for p, h in sources.items()):
        raise ValueError("The published FPP sources differ from the frozen revision.")
    save_json(MANIFEST, dict(revision=BASE, archive_sha256=comparison["archive_sha256"], sha256=sources))


def check():
    sources = json.loads(MANIFEST.read_text(encoding="utf8"))["sha256"]
    failures = [p for p,h in sources.items() if not (ROOT/p).is_file() or digest((ROOT/p).read_bytes()) != h]
    if failures:
        raise ValueError("Modified or missing published FPP source: " + ", ".join(failures))
    return sources


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record-archive", type=Path)
    args = parser.parse_args()
    if args.record_archive:
        read_archive(args.record_archive)
    print(f"{len(check())} complete published FPP files match the supplied archive byte for byte.")
