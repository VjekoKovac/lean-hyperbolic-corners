"""Supplementary source and import checks. The kernel checks are separate."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parents[1]
files = subprocess.check_output(['git', 'ls-files', '-z', '*.lean'], cwd=root).decode().split('\0')
sources = {f[:-5].replace('/', '.'): (root/f).read_text() for f in files if f}
config = json.loads((root/'comparator.json').read_text())
assert config['theorem_names'] == ['HyperbolicCorners.theorem1']
assert config['definition_names'] == []
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert (config['challenge_module'], config['solution_module']) == ('Challenge', 'Solution')

imports = {}
for mod, src in sources.items():
    text = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
    imports[mod] = re.findall(r'^(?:public )?import (\S+)', text, re.M)
    assert all(m in sources or m.startswith('Mathlib.') for m in imports[mod]), mod
    if mod == 'Challenge':
        assert all(m.startswith('Mathlib.') for m in imports[mod])
        assert len(re.findall(r'\bsorry\b', text)) == 1
        continue
    bad = re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|run_cmd)\b|decide\s+\+native', text)
    if bad:
        raise SystemExit(f"Review {bad.group(0)} in {mod}")

seen = set()
stack = ['Solution']
while stack:
    mod = stack.pop()
    if mod not in seen:
        seen.add(mod)
        stack.extend(m for m in imports[mod] if m in sources)
assert 'Challenge' not in seen
print(f"Scanned {len(sources)} Lean files. One placeholder in the standalone Challenge.")
print(f"Solution imports {len(seen)-1} project modules transitively. Challenge is absent.")
print("No admission, axiom declaration or native proof marker found outside the challenge.")

spec = sources['Challenge']
defs = sources['HyperbolicCorners.Defs']
for name in ['CornerFree', 'Admissible', 'M']:
    def body(src):
        return src.split('def ' + name + ' ', 1)[1].split('\n\n', 1)[0].strip()
    assert body(spec) == body(defs), name
def target(src):
    return src.split('theorem theorem1 :', 1)[1].split(':= by', 1)[0].strip()
assert target(spec) == target(sources['Solution'])
print("Identical source types for theorem1 and matching source definitions of CornerFree, Admissible and M.")
for filename in ('Challenge.lean', 'HyperbolicCorners/Defs.lean', 'Solution.lean', 'comparator.json'):
    print(hashlib.sha256((root/filename).read_bytes()).hexdigest(), filename)
