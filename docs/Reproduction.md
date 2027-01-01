# Reproducing the public sources

[Build and test](../README.md#build-and-test) · [Checks](../CONTRIBUTING.md#verify-your-changes) · [CI](../.github/workflows/lean.yml)

Use the toolchain, package metadata and verifier at the revision being tested.
The library depends only on Lean and Std. The documentation checks use Node.js
22 or later. The local archive fixtures require Python 3.10 or later.

## Public file boundary

The repository contains library sources, proofs, tests, usage guides, evidence
for readings, contribution requirements and files needed to reproduce those
results. Preserve citations, limiting assumptions and counterexamples.

Keep working notes, drafts and unpublished material under the ignored
`private/` directory. Never force-add that directory. Check the full diff,
including generated files, before adding a path to the sorted
[public inventory](../catalog/distribution.json).

Install the [local hooks](../.githooks/pre-commit) once in a fresh checkout.
If you already use custom hooks, integrate both checks into those hooks.

```sh
git config --local core.hooksPath .githooks
node scripts/CheckPrivacy.mjs --source
node scripts/CheckPrivacy.mjs --staged
node scripts/CheckPrivacy.mjs --history --all
```

The staged check reads the Git index. The [push check](../.githooks/pre-push)
inspects the proposed tips and their ancestors. The history check needs a
complete clone. Checks on a hosting service run after transfer. Use the local
checks before sharing changes. Review prose and generated data manually as
well. Pattern checks cannot recognize every sensitive statement.

In a Git checkout the source check compares the selection with tracked and
nonignored files. In an extracted package it uses the inventory and source
tree. The guard checks encoded and nested paths, document names and the
closed format of [public attestations](reviews/README.md#public-register).
Keep completed assessments and permissions private. The catalog checks each
attestation against the current module fingerprint. Verification of consent,
identity and independence requires the original records.

The [blank form](reviews/README.md) has a content check so that filling it
in at the same path cannot silently publish a report. When revising the
instructions, inspect the full text and add its SHA-256 digest with LF line
endings to the [guard](../scripts/CheckPrivacy.mjs). Retain earlier blank
forms' digests for historical checks.

CI checks history and sources before the core build. The optional adapter
job depends on the completed core job. To check metadata for an intended
numeric tag and date, run `node scripts/CheckDistribution.mjs --release X.Y.Z YYYY-MM-DD`
with those values after regenerating the views. This stricter mode rejects
development metadata. It checks the local inputs only.

## Clean build

Run from the project root with the pinned Lake binary on the executable path.
Use `./lake.ps1` on Windows when the local toolchain is installed.

On a memory-constrained machine, run one job at a time and set
`export LEAN_NUM_THREADS=1` in a POSIX shell or `$env:LEAN_NUM_THREADS = '1'`
in PowerShell before starting. The finder limits concurrent import checks to
the smaller of three and the specified positive thread count. Run the two
[Mathlib import checks](Mathlib.md) separately after the core checks finish.
Even a single full Mathlib import can require substantial memory.

```sh
lake env node scripts/Reproduce.mjs --preview
node scripts/CheckReceipt.mjs .lake/replication-<id>
```

Use the directory printed by the first command. The [snapshot code](../scripts/Snapshot.mjs)
checks the source list and writes a separate LF-normalized package. The runner
builds a clean copy, tests the proofs, replays the kernel, regenerates the views,
and compiles the README client and [Workshop](Workshop.md). The receipt binds
the files, checks and outputs to that source snapshot. Verification checks
consistency and does not authenticate authorship or independent replication.
The local and preview modes both exclude the ignored directory.

The optional archive tests run with `python3 -B scripts/TestArchive.py`.
The [archive utility](../scripts/Archive.py) accepts a verified preview directory
and supports `--check` to recheck an existing local ZIP.
