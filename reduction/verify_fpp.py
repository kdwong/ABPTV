"""Check all published spherical FPP sources against the supplied archive."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

from inventory import BASE, RCG, ROOT, git, save_json

RECEIPT = ROOT / "reduction/verification/fpp-example"
MANIFEST = RECEIPT / "protected-sources.json"
# These eight independent files are preserved in the published revision.
ARCHIVED = {
    f"{RCG}/SphericalFPP/{name}.lean"
    for name in (
        "CartanEigen", "CartanMultiplicityRestriction", "HarishChandraTypeB",
        "ImaginaryTypeB", "OriginalCartanRankOne", "OriginalFPPFromLongForm",
        "OriginalSphericalConstituent", "SplitLinearFPP",
    )
}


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
    record = json.loads(MANIFEST.read_text(encoding="utf8"))
    sources = record["sha256"]
    if record["revision"] != BASE or len(sources) != 54 or not ARCHIVED <= sources.keys():
        raise ValueError("The original spherical FPP manifest is incomplete.")
    failures = []
    for p, h in sources.items():
        path = ROOT / p
        if p in ARCHIVED:
            if path.exists() or digest(git("show", BASE + ":" + p)) != h:
                failures.append(p)
        elif not path.is_file() or digest(path.read_bytes()) != h:
            failures.append(p)
    if failures:
        raise ValueError("Modified or missing published FPP source: " + ", ".join(failures))
    return sources


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record-archive", type=Path)
    args = parser.parse_args()
    if args.record_archive:
        read_archive(args.record_archive)
    sources = check()
    print(f"{len(sources) - len(ARCHIVED)} retained FPP files and {len(ARCHIVED)} in Git history "
          "match the supplied archive byte for byte.")
