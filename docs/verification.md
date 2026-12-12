# Verification record

The checked target is `HyperbolicCorners.theorem1` in [Solution.lean](../Solution.lean).
The reference is [Challenge.lean](../Challenge.lean), reviewed against the
manuscript in [the statement report](../reviews/statement.md). The repository
uses separate Lake libraries for the challenge and the solution.
The source layout follows the [reference Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-10-21-000004&version=1).
For this project the submission path is the repository root, the configuration
is [comparator.json](../comparator.json), and the main declaration is
`HyperbolicCorners.theorem1`. Use the full Git SHA of the published revision.

## Local results

| Check | Result and evidence |
| --- | --- |
| Source and import audit | [67 Lean files](../verification/audit.txt). The 62 project modules in the solution closure exclude the challenge. The three definitions and the theorem type agree at source level. |
| Build and axiom reports | [Build](../verification/build-axioms.txt) completed successfully. [The build script](../verification/build-scripts.txt) checked all 29 requested reports. |
| Rebuild | [Fresh build](../verification/fresh-build.txt) with an empty project build directory and cached pinned dependencies. [Input comparison](../verification/rebuild-inputs.txt) covers the Lean sources and Lake files. |
| Statement and proof comparison | [Lean Comparator](../verification/comparator.txt) accepted the challenge and solution comparison. Both nanoDa and Lean's default kernel accepted the solution. |
| Unproved candidate | [Negative control](../verification/negative-control.txt) returned exit code 1 and reported the illegal axiom `sorryAx`. |
| Altered extremum | [Definition control](../verification/definition-control.txt) returned exit code 1 and named `HyperbolicCorners.M` as the mismatch. |
| Additional kernel replay | [con-ron](../verification/con-ron.txt) with `--verified --jobs=2` accepted 56,522 declarations and exited with code 0. |
| Palomar preparation | [Schema, metadata, provenance and Lean source checks](../verification/metadata.txt) passed for the pinned revisions below. |
| Workflow | [actionlint and Bash syntax checks](../verification/workflow.txt) passed. The GitHub runner installation step was not exercised locally. |
| Declaration types | [Index generation](../verification/index.txt) read the elaborated types from Lean after the build. |

The primary axiom report is

~~~text
'HyperbolicCorners.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The three names are the complete allowlist. The proof has no custom axioms,
admitted lemmas or native evaluation assumptions. `Axioms.lean` also
prints the three definitions and the target. In [the config](../comparator.json)
`definition_names` is empty because there are **no holes in the definitions**.
The standalone challenge has exactly one `sorry`, in the proof of the
reference statement. It produces the expected warning when the comparator
builds the reference. The zero admission counts in `formalization.yaml`
refer to the solution and its definitions. The challenge is outside the
default build targets and the proof import graph.

The numerical steps use proof-producing Lean tactics including `norm_num`,
`ring`, `field_simp`, `linarith`, `nlinarith`, `positivity`, `omega`
and ordinary `decide`. Examples include the volume budget in [Supply](../HyperbolicCorners/Auto/Supply.lean),
the integral of the cutoff polynomial in [Cutoff](../HyperbolicCorners/Auto/Cutoff.lean),
and the logarithm estimate in [Entropy](../HyperbolicCorners/Auto/Entropy.lean).
No floating-point certificate is needed. The Python scripts organize checks
and documentation. They supply no mathematical premises to Lean.

## Reproduction on Linux

The toolchain is Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with Lake 5.0.0-src+611c117.
Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
See [versions](../verification/versions.txt) for the other dependency
commits, Python packages and hashes of the Linux checker binaries.
[Input digests](../verification/inputs.txt) cover all Lean files,
the Lake manifest and configuration, the toolchain and the Comparator config.

Run in a Git checkout with Elan, Git, Bash, Python 3 and working bubblewrap.
The build script runs `lake build` and `lake env lean Axioms.lean`.

~~~bash
export LEAN_NUM_THREADS=2
tail -n +2 verification/inputs.txt | sha256sum -c -
python3 scripts/audit.py
bash scripts/cache.sh
bash scripts/build.sh
bash scripts/compare.sh
bash scripts/negative-control.sh
bash scripts/definition-control.sh
bash scripts/replay.sh
python3 scripts/index.py
git diff --exit-code -- docs/index.md
~~~

`scripts/cache.sh` requests the dependency cache for the actual Mathlib
imports. The fresh build used a second directory with the source files,
Lake configuration, manifest, toolchain and a shared dependency cache.
No local project build objects were copied to it.

`scripts/compare.sh` runs `lake comparator --config comparator.json`.
The local host required the [documented bubblewrap wrapper](../verification/host/README.md).
The exact invocations on that host were

~~~bash
verification/host/run.sh bash scripts/compare.sh
verification/host/run.sh bash scripts/negative-control.sh
verification/host/run.sh bash scripts/definition-control.sh
~~~

The first negative control proposes the challenge as its own solution.
The second changes only the challenge's supremum to one plus the supremum
in a disposable copy. It builds both modules there and retains the last
ten lines of Comparator output. Both control scripts require a particular
diagnostic as well as a nonzero exit status.

`scripts/replay.sh` makes a **separate export** of the same solution
with the theorem, permitted axioms and Lake's primitive roots. The replay
log includes the exact command, SHA-256 digest and verdict. The exported
file is temporary. The log describes one modelled `Lean.Syntax` inductive
block with 30 generated records checked by the fold and excluded from the
file count. This replay does not claim byte identity with an export made
by the registry. The local comparison itself rebuilds and exports both
inputs with Lake's sandbox enabled.

## Metadata and CI

To repeat the [metadata check](../scripts/check-metadata.py), use a
Python environment with the packages listed below. The checker verifies
the two Git revisions before importing the registry code.

~~~bash
python3 -m pip install PyYAML==6.0.3 jsonschema==4.26.0 referencing==0.37.0
git clone https://github.com/PalomarRegistry/PalomarSubmission.git ../palomar
git -C ../palomar checkout --detach e54accd4d2753bddebc7a485cad6f6ca73ec6df5
git clone https://github.com/mathlib-initiative/formalization.yaml.git ../schema
git -C ../schema checkout --detach 99c678e569c7c4c0772db297c5ddd5e4c9b6322e
python3 scripts/check-metadata.py ../palomar ../schema
~~~

[Lean build](../.github/workflows/lean.yml) runs on pushes, pull requests
and manual dispatches. The workflow pins its actions and uses Ubuntu 24.04.
It fetches the compiled dependencies, builds the project, audits the
axioms, builds bubblewrap 0.12.0 with the upstream Palomar installer,
runs Comparator, checks rejection of the unproved candidate and invokes
con-ron. The installer targets an ephemeral GitHub runner. It can install
an AppArmor profile specific to the bubblewrap executable when needed.
The separate definition control and metadata checks were run locally.

## Review and limitations

All reviews are **AI reviews**. The [statement](../reviews/statement.md)
and [clarity](../reviews/clarity.md) reviewers did not write the challenge.
The [lower-bound](../reviews/lower.md), [entropy](../reviews/entropy.md),
[Fourier](../reviews/fourier.md) and [frequency](../reviews/frequency-estimates.md)
reports identify their scopes and contributions. The Fourier review includes a
second assembly of the upper bound. These checks complement the kernel runs.
No human sign-off is asserted.

The local results cover the full two-sided Theorem 1. The proof guide
identifies the specialized auxiliary estimates and changes of constants.
No claim is made here of an official Palomar verification, editorial
acceptance, hosted workflow result or exhaustive formalization of the
manuscript's auxiliary generalizations.
