"""Check that the published proof and PDF are the locally verified artifacts."""

from hashlib import sha256
import json
from pathlib import Path


def main():
    root = Path(__file__).resolve().parents[1]
    formal = root / "formal"
    entries = json.loads((formal / "verification/source-hashes.json").read_text(encoding="utf-8-sig"))
    if len(entries) != 52:
        raise SystemExit("Expected 52 verified source/configuration entries.")
    for entry in entries:
        path = (formal / entry["path"]).resolve()
        if not path.is_relative_to(formal.resolve()):
            raise SystemExit("Manifest path escapes formal/.")
        if sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
            raise SystemExit(f"Source hash mismatch: {entry['path']}")
    pdf = root / "output/pdf/explicit-kuramoto-bound.pdf"
    expected_pdf = "14444beeabd171fc5459d639ebe520f9b53fcba83a9d10eabcccf5baf5e3485c"
    if sha256(pdf.read_bytes()).hexdigest() != expected_pdf:
        raise SystemExit("Paper hash mismatch.")
    print("PASS: all 52 verified source/configuration files and the paper PDF match.")


if __name__ == "__main__":
    main()
