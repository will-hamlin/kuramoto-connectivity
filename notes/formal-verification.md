# Formal verification work — 2026-11-28

The full M2 theorem is formally verified in Lean 4.19.0. The graph theorem,
its torus formulation, and its critical-connectivity consequence are in
`../formal/Kuramoto/Final.lean`. An independent clean rebuild, compiled-statement
audit, and transitive axiom audit of 514 imported project theorems passed.
Analytic review, exact arithmetic, and Lean proof checking are distinct
evidence levels; the result now has all three.

## Exact target and trust boundary

For every finite simple undirected unweighted graph with n >= 2, minimum
degree divided by n-1 at least 3/4 - 2^-601 implies that every local minimum
of minus the unordered-edge cosine sum is synchronized modulo 2*pi.
Local minima include degenerate minima. PSD equilibria are not a substitute.

Formal definitions use real phase lifts, the ordered-edge sum divided by two,
and `Real.cos (theta u - theta v) = 1` for synchronization. The equivalence
with the torus formulation is proved in `Torus.lean`, using the continuous
quotient map and actual angle representatives. No continuity of the choice
of representatives is assumed.

No unproved source inequality will be introduced as a global axiom. Any lemma
with analytic input hypotheses is a conditional lemma, not the full theorem.
No `sorry`, `admit`, `native_decide`, or custom axioms are allowed in the
checked library. Audit `#print axioms` on final declarations.

## Dependency map

1. Graph definitions, normalization, real-lift formulation.
2. Local minimum implies equilibrium and Hessian PSD.
3. Source order-parameter inequalities and the semicircle argument.
4. Explicit scalar order-parameter estimate.
5. Complement graph counting and four-cluster extraction.
6. Bulk test function: trigonometric remainders, cancellation, counting.
7. Ideal exceptional geometry and perturbation/weight repair.
8. Exact constants and negative quadratic-form assembly.
9. Degenerate quarter-turn cubic descent and graph contradiction.
10. Final unconditional graph theorem and torus statement audit.

The full theorem must depend on actual proofs of all steps above. Merely
assuming the bulk or clustering estimates in an assembly theorem is not a
formal verification of the research claim.

## Toolchain

Lean 4.19.0, compiler commit 6caaee842e94.
Mathlib v4.19.0, tag resolves to
c44e0c8ee63ca166450922a373c7409c5d26b00b.
The portable Lake configuration pins mathlib and all transitive dependencies.
The Windows checkout reuses cached dependencies through ignored junctions;
none of those local paths appears in the tracked Lake configuration.

## Complete proof map (clean build and axiom audit passed)

- `Basic.lean`: actual graph energy, synchronization modulo integer turns, exact target proposition.
- `Calculus.lean`: local minimum implies every equilibrium equation and Hessian PSD, including degenerate minima.
- `Torus.lean`: continuous quotient map, lift of local minima, equivalence of synchronization, transfer to the actual torus target.
- `Stability.lean`: complex test PSD and positive loop-inclusive local field.
- `MomentIdentity.lean`: moment identities and source Lemma 1 from actual local minimality.
- `GraphOrderParameters.lean`, `Proposition.lean`, `Semicircle.lean`, and `OrderParameters.lean`: source inequalities proved from graph local minimality, then the exact scalar finite-error estimate.
- `Constants.lean`: exact parameters, normalization, and conditional scalar negativity assembly.
- `Descent.lean`: positive cubic mass precludes local minimality.
- `BulkAlgebra.lean`: centered finite moment identity, four-cycle sign, and odd weighted symmetrization.

- `Clustering.lean` and its imports: four large narrow arcs derived by pruning and finite counting from the actual graph hypotheses.
- `ClusterUpgrade.lean`: saturated clusters, centered deviations, and the required explicit error bounds.
- `BulkEstimate.lean` and its imports: the actual graph bulk Hessian bound, including missing-edge counts and the actual exceptional cardinality.
- `RowWeights.lean` and its imports: the actual exceptional-vertex unit test vector and strict row negativity; see `../formal/exceptional-verification.md`.
- `BlockDecomposition.lean` and `Assembly.lean`: PSD block decomposition and explicit negativity force both exceptional cardinality and offset variance to vanish.
- `FourCluster.lean`, `QuarterGraph.lean`, and `ExactCluster.lean`: local-minimum transport modulo turns and exact-quarter cubic descent, followed by the graph degree contradiction.
- `Final.lean`: unconditional universal real-phase and torus synchronization, then the infimum bound in `CriticalConnectivity.lean`.

All 47 project proof modules are transitively imported by `Final.lean`; the
default library imports that module. `Audit.lean` explicitly requires the final
declarations and traverses the union of all project theorem axiom dependencies.

## Verification evidence

- `formal/verification/clean-build.log`: every project module rebuilt from source with no proof errors. Ordinary tactic-style and unused-variable warnings remain.
- `formal/verification/axioms.log`: all 514 imported project theorems audited; dependency union contains only `propext`, `Classical.choice`, and `Quot.sound`.
- `formal/statement-check.log` and `formal/statement-audit.md`: independent inspection of compiled theorem types and unfolded mathematical definitions passed.
- `formal/verification/negative-control.log`: a separate synthetic axiom was rejected by the audit. The control is not part of the proof library.
- `formal/verification/source-hashes.json`: exact checked source/configuration bytes. Git preserves these bytes without line-ending conversion.
- `formal/dependency-audit.json`: all nine dependency revisions match the manifest, with clean worktrees.

Paths in this evidence list are relative to the repository root. The detailed
independent report is `../formal/kernel-audit.md`. No source-paper inequality
is assumed as an axiom, and no `sorry`, `admit`, or native decision oracle is
used by the verified theorem.

## Intentional formal proof refinements

- The pruned complement keeps edges satisfying the scalar defect bound
  `cosineDefect + 2 <= w^2/8`, then proves their circular distance from an
  antipode is at most w. This can retain fewer edges than the manuscript's
  angular cutoff; the same explicit degree-loss bound follows from Markov's
  inequality. It is not a line-for-line translation.
- The ideal exceptional-sector proof uses a rational relaxation with its
  denominator retained. This gives a squared gap at least m^2/16384, sufficient
  for the manuscript's required kappa. The circular reduction uses sign flips
  of sine/cosine coordinates rather than cyclic sectors.
- The bulk proof specializes to h <= 1/64 (the final value), permitting loose
  ordered-pair moment bounds. The doubled Taylor error is still below 1/4,
  so the final bulk constants c=1/4 and C=22 remain unchanged.
- Graph positivity uses an exact symmetric energy difference and a limit of
  sine quotients to derive the Hessian condition from actual local minimality.

## Human and AI review status

The theorem is still pending Will's human review. Formalization is AI-assisted,
with separate workers assigned to graph calculus, scalar estimates, and
exceptional geometry. Fresh agents separately audit the theorem statement
and compiled proof dependencies. Their reports are `../formal/statement-audit.md`
and `../formal/kernel-audit.md`. Both theorem-statement interpretation and
the formal proof's trust boundary are explicit. Will's human review remains
pending; no human endorsement, cross-model-family review, or external
submission is claimed.
