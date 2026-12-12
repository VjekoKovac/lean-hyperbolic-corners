# Reproducing the comparator run on the original Linux host

On a normal Linux installation of Lean 4.36 with working bubblewrap, run
`bash scripts/compare.sh` from the project root.

The execution host used for the archived comparison has no writable
`/root` mountpoint and does not permit the netlink setup for loopback.
Here the Lean installation and project were under `/workspace`.
We ran `verification/host/run.sh bash scripts/compare.sh`. The outer
bubblewrap process supplies the mountpoints. For offline phases,
`offline-bwrap` creates an empty network namespace with loopback down
before calling bubblewrap and keeps that namespace for the subprocess.
Lake's sandbox, exporter and kernel checks remain enabled.

Both scripts are reproduced from the [verification host support in
lean-carbery-rectangle](https://github.com/VjekoKovac/lean-carbery-rectangle/tree/40c986f4ba9ff97b56cfe010af2a84de3d7d48b1/verification/host),
originally from [lean-variation-graphs](https://github.com/VjekoKovac/lean-variation-graphs/tree/ca34f8bdef70eed752e285ed7189e28c9a57dd9e/verification/host),
under the Apache License 2.0. They are specific to this execution host.
