# Review guide for Will

The exact statement to review is:

> For every finite simple undirected unweighted graph G on n>=2 vertices with delta(G)/(n-1)>=3/4-2^-601, every local minimum of E_G(theta)=-sum over unordered graph edges of cos(theta_u-theta_v), on (R/2pi Z)^n, has all phases equal modulo 2pi.

This includes non-strict and degenerate local minima. It says nothing about almost-everywhere convergence. No claim is made that the exact critical connectivity has been determined.

Read the complete assembly in `../proofs/m2-theorem.md`, then these key steps:

1. **Clustering:** `m2-clustering.md`, especially the complement pruning cost, the count of good vertices, and the selection of the second opposite pair. Confirm that no large-n limit is used.
2. **Bulk test:** `m2-bulk.md`, equations B17–B24 and B29–B33. Check signs and factors for ordered versus unordered adjacent pairs, and the actual exceptional fraction.
3. **Exceptional gap:** `m2-exceptional.md`, G4–G5 and H3–H6. Check the explicit uniform gap, exact weight-repair cost and perturbation bound.
4. **Finish:** theorem Steps 3–4. Check the two strictly negative coefficients, cubic descent, and retention of the final degree minus one.

The arithmetic can be replayed with the pinned WSL Python:

    python certify/m2_constants.py

Its 36 rational checks are a ledger, not a proof of the analytic inequalities. Separate AI review reports are beside the proof files, including an independent full-proof review that did not read earlier verdicts. All report PASS. That is not a substitute for your review or outside expert review. Record any step you cannot assess in the manuscript's review disclosure before submission; none has been represented as human-approved.

This guide identifies the remaining human-review deliverable. The constants script requires Python and SymPy.

## Formal statement review

The full theorem now has a Lean proof in `../formal/Kuramoto/Final.lean`.
The separate build and axiom audit are documented in `../formal/README.md`.
For your statement review, compare these definitions directly to the quoted
claim above:

- `Basic.lean`: `energy`, `connectivity`, `Synchronized`, and `ExplicitSynchronizationBound`.
- `Torus.lean`: `torusEnergy`, `TorusSynchronizationBound`, and the proved transfer from real phase lifts.
- `CriticalConnectivity.lean`: `SynchronizingThreshold`, `sufficientThresholds`, and `criticalConnectivity`.
- `Final.lean`: the four final theorem declarations, particularly `torusSynchronizationBound` and `criticalConnectivity_le_explicit`.

Lean checks that the formal conclusions follow from the formal definitions.
Your review of whether those definitions express the intended research claim
remains a separate deliverable. The independent AI statement audit is
`../formal/statement-audit.md`; it is not a claim of your approval.
