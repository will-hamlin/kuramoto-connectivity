# Verification

**Result:** μ_c ≤ 3/4 − 2⁻⁶⁰¹ for the energy-local-minimum convention and connectivity δ/(n−1).

The [complete Lean theorem](../formal/Kuramoto/Final.lean) covers every finite simple undirected unweighted graph with at least two vertices, including degenerate local minima on the actual quotient torus.

## What passed

| Check | Recorded result |
| :--- | :--- |
| Clean local build | All 47 proof modules and the top-level library passed |
| Per-theorem axiom traversal | 514 theorem declarations passed |
| Shared-dependency axiom traversal | Same 514 declarations; only the three standard foundations |
| Independent compiled-statement inspection | Exact threshold, graph class, energy, normalization, topology, and quantifiers matched |
| Synthetic-axiom negative control | Correctly rejected with the expected error |
| Source/configuration manifest | All 52 files matched their recorded SHA-256 hashes |

The theorem count includes generated equation and auxiliary proof declarations. It is not a count of independently named mathematical lemmas.

Evidence: [clean build](../formal/verification/clean-build.log), [final axiom audit](../formal/verification/axioms.log), [per-theorem audit](../formal/verification/axioms-per-theorem.log), [statement audit](../formal/statement-audit.md), [compiled definitions](../formal/statement-check.log), [negative control](../formal/verification/negative-control.log), and [source hashes](../formal/verification/source-hashes.json).

The [GitHub workflow](https://github.com/will-hamlin/kuramoto-connectivity/actions/workflows/lean.yml) performs a separate Linux rebuild and reruns the final audits. Its live result is reported by GitHub; the checked-in logs record the earlier local verification.

## Toolchain and trust boundary

- Lean 4.19.0, compiler commit `6caaee842e94`.
- Mathlib v4.19.0, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- All nine dependency revisions were checked against the pinned manifest; their worktrees were clean. See [dependency audit](../formal/dependency-audit.json).
- Allowed foundations: `propext`, `Classical.choice`, and `Quot.sound`.
- No source-paper inequality, numerical oracle, `sorry`, or custom axiom is assumed by the final result.

The local verification rebuilt this project's proofs using pinned, prebuilt dependency artifacts. It did not rebuild the Lean compiler or all of mathlib. The trust boundary includes the compiler/kernel, imported artifact integrity, the standard foundations, and the correspondence between the mathematical claim and formal definitions. Independent AI statement review is documented; human review and journal peer review remain pending.

## How the audit works

`formal/Audit.lean` requires all four final declarations and selects every imported theorem in the `Kuramoto` namespace. It rejects an empty selection. Lean's own `CollectAxioms.collect` traverses theorem types, values, and their transitive dependencies in the checked kernel environment. A shared visited set avoids repeated traversal, and every discovered axiom must belong to the allowlist.

The original per-theorem traversal and the final shared traversal checked identical declaration sets. A separate synthetic-axiom fixture was rejected by the final loop. That fixture is not imported by the proof library.

An initial audit-script syntax typo was corrected before the successful runs; its superseded log is retained for transparency. No mathematical proof module changed during the independent clean-build/audit stage.

## Reproduce

From the repository root:

```sh
python3 scripts/verify_sources.py
cd formal
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean StatementCheck.lean
```

The source-hash check establishes artifact identity; the Lean build and axiom audit establish the formal proof. These are separate checks. Git preserves the exact formal-source bytes, including existing line endings.
