# Kuramoto Lean formalization

**Formally verified in Lean 4.19.0.** The complete theorem is in
`Kuramoto/Final.lean`. An independent clean build, compiled-statement audit,
and transitive axiom audit of 514 project theorems passed.

The proved statement is `Kuramoto.ExplicitSynchronizationBound`, defined in `Kuramoto/Basic.lean`:
for every finite simple graph on `Fin n`, with `2 ≤ n` and
`minDegree / (n - 1) ≥ 3/4 - 1/2^601`, every actual local minimum of the graph
energy has all phases equal modulo `2*pi`. `Torus.lean` proves the connection
with the actual quotient torus. The result includes non-strict, degenerate
local minima; PSD is derived as a necessary condition, then a cubic descent
argument handles the final degenerate configuration.

The final declarations are:

- `Kuramoto.synchronized_of_connectivity`: arbitrary finite vertex types and real phase lifts.
- `Kuramoto.explicitSynchronizationBound`: the fixed real-phase target.
- `Kuramoto.torusSynchronizationBound`: actual local minima on `(R/(2*pi*Z))^n`.
- `Kuramoto.criticalConnectivity_le_explicit`: `criticalConnectivity <= 3/4 - 1/2^601`.

## Reproduce

Install the Lean toolchain through elan, then from this directory:

```text
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean StatementCheck.lean
```

On Windows, `../scripts/check_formal.ps1 -Lake <path-to-lake.exe>` runs the
build and audit and writes logs plus a source SHA-256 manifest to `verification/`.

`lean-toolchain` pins Lean 4.19.0. `lakefile.toml` and `lake-manifest.json`
pin mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0),
and pin its transitive dependencies. The Windows development checkout reuses
already-installed dependencies through ignored filesystem junctions; the
tracked configuration has no dependency on those local paths.
Git line-ending conversion is disabled under `formal/` so the committed files
retain the exact bytes recorded by the verification hashes.

All theorem proofs use Lean's kernel. `norm_num`, `ring`, and `nlinarith`
produce proof terms; floating-point numerics are not used. No custom axioms,
`sorry`, `admit`, or `native_decide` are permitted. Axiom auditing shows
only the ordinary foundations (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

The default library imports `Kuramoto.Final`, which transitively imports all
47 project proof modules. `Audit.lean` requires the four final declarations
to exist and checks the union of every imported Kuramoto theorem's transitive
axioms, using Lean's dependency collector with shared traversal state.
`../notes/formal-verification.md` records the proof map and intentional
refinements to the analytic presentation. The independent statement audit
checks the graph class, energy, topology, normalization and quantifiers.
The final reports are `kernel-audit.md` and `statement-audit.md`; successful
build/audit output and source hashes are retained in `verification/`.

The mathematical strategy follows Lepsveridze–Zhang, arXiv:2608.20010v1,
with the explicit bounds developed in this workspace. Formalization and
compiler-driven proof development are AI-assisted. Will's human review remains
pending. This repository is a public research draft; no journal peer review is claimed.
