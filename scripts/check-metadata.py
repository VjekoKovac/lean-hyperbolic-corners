# Adapted from VjekoKovac/lean-carbery-rectangle, 40c986f4ba9ff97b56cfe010af2a84de3d7d48b1, Apache-2.0.
# Updated to the PalomarSubmission revision used for this project.
"""Check formalization metadata and Lean source layout using the pinned registries.

Usage: python3 scripts/check-metadata.py PATH_TO_PALOMARSUBMISSION PATH_TO_SCHEMA_CHECKOUT
Dependencies: PyYAML and jsonschema.
"""
import json
from pathlib import Path
import subprocess
import sys

from jsonschema import validators
from referencing import Registry, Resource
import yaml

ROOT = Path(__file__).resolve().parents[1]
PALOMAR_REV = "e54accd4d2753bddebc7a485cad6f6ca73ec6df5"
SCHEMA_REV = "99c678e569c7c4c0772db297c5ddd5e4c9b6322e"


def checkout(argument, revision):
    path = Path(argument).resolve()
    head = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if head != revision:
        raise SystemExit(f"Expected {revision} in {path}, got {head}")
    return path


if len(sys.argv) != 3:
    raise SystemExit(__doc__)
palomar = checkout(sys.argv[1], PALOMAR_REV)
schema_dir = checkout(sys.argv[2], SCHEMA_REV)
sys.path.insert(0, str(palomar))
from scripts.source_requirements import inspect_lean_sources
from scripts.submission_contract import load_formalization_metadata, normalized_provenance

metadata_file = ROOT / "formalization.yaml"
metadata = yaml.safe_load(metadata_file.read_text())
schema = json.loads((schema_dir / "schema/formalization.schema.json").read_text())
documents = [json.loads(path.read_text()) for path in (schema_dir / "schema").glob("*.json")]
registry = Registry().with_resources((doc["$id"], Resource.from_contents(doc)) for doc in documents)
validators.validator_for(schema)(schema, registry=registry).validate(metadata)
print(f"formalization.yaml schema {SCHEMA_REV}: PASS")
normalized_provenance(load_formalization_metadata(metadata_file))
print(f"Palomar metadata and provenance {PALOMAR_REV}: PASS")
stats, issues = inspect_lean_sources(ROOT)
if issues:
    raise SystemExit("\n".join(str(issue) for issue in issues))
print(f"Palomar Lean source format: PASS ({stats['files_checked']} files)")
