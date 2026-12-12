"""Write the statement index using Lean's elaborated types and declaration ranges."""
from collections import Counter, defaultdict
from pathlib import Path
import json
import re
import subprocess
import textwrap

root = Path(__file__).resolve().parents[1]
files = [Path('Solution.lean'), Path('HyperbolicCorners/Defs.lean'),
         Path('HyperbolicCorners/Extrema.lean'), Path('HyperbolicCorners.lean')]
files.extend(sorted(f.relative_to(root) for f in (root/'HyperbolicCorners/Auto').glob('*.lean')))
program = "module\n" + ''.join(f"import all {'.'.join(f.with_suffix('').parts)}\n" for f in files)
program += """
import Lean
open Lean
set_option pp.maxSteps 200000
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  Elab.Command.liftTermElabM do
    for mod in env.header.moduleNames do
      if mod == `Solution || (`HyperbolicCorners).isPrefixOf mod then
        let some idx := env.getModuleIdx? mod | continue
        for c in env.header.moduleData[idx.toNat]!.constants do
          let n := privateToUserName c.name
          if n.isInternal then continue
          let some r ← findDeclarationRanges? c.name | continue
          let ty ← Meta.ppExpr c.type
          let record := Json.mkObj [("file",toJson mod.toString),
            ("line",toJson r.selectionRange.pos.line), ("name",toJson n.toString),
            ("type",toJson (ty.pretty 100))]
          IO.println record.compress
"""
result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=program,
                        capture_output=True, text=True)
if result.returncode:
    raise SystemExit(result.stdout + result.stderr)
index = defaultdict(list)
for row in result.stdout.splitlines():
    d = json.loads(row)
    src = Path(*d["file"].split(".")).with_suffix('.lean')
    index[src, d["line"]].append(d)

pattern = re.compile(r"^(?:@\[.*?\] )?(private )?(?:noncomputable )?"
                     r"(theorem|lemma|def|abbrev|structure|instance)\s+(\S+)")
output = []
counts = Counter()
for file in files:
    output.append(f"## {file.stem}\n")
    for line, src in enumerate((root/file).read_text().splitlines(), 1):
        m = pattern.match(src)
        if not m:
            continue
        private, kind, name = m.groups()
        matches = index[file, line]
        if len(matches) > 1:
            matches = [d for d in matches if d["name"].split(".")[-1] == name]
        if len(matches) != 1 or "⋯" in matches[0]["type"]:
            raise ValueError(f"Check the signature at {file}:{line}")
        d = matches[0]
        if name != ":" and not d["name"].endswith(name):
            raise ValueError((file, line, name, d["name"]))
        counts[kind] += 1
        sig = textwrap.indent(d["type"].strip(), "  ")
        output.append(f"**{private or ''}{kind}** [`{d['name']}`](../{file}#L{line})\n\n"
                      f"~~~lean\n{sig}\n~~~\n")
total = sum(counts.values())
claims = counts['theorem'] + counts['lemma']
intro = f"""# Formal declarations

The {total} source declarations below include {claims} theorems and lemmas.
Follow each name to its proof, definition or structure fields.
Lean prints the elaborated types with the section variables and hypotheses
they use. The display uses ordinary Lean notation, suppressing implicit
arguments at applications. Each private name is shown within its own file.

This includes the independent finite-scale checks in Band, Elementary
and HyperbolicCorners. It excludes generated recursors, projections, local
proof steps, the standalone challenge and the reporting commands.
After building, run `python3 scripts/index.py` to regenerate the index.
The [proof guide](proof.md) groups the results by manuscript section.
"""
(root/"docs/index.md").write_text("\n".join([intro] + output))
print(f"Indexed {total} declarations in {len(files)} modules, including {claims} lemmas and theorems.")
