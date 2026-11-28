# Exceptional-vertex formal proof map

The final theorem in this part is `Kuramoto.Exceptional.exceptional_row_negative` in `Kuramoto/RowWeights.lean`. It concerns the actual finite simple graph and the actual centered bulk test vectors. Its conclusion is an existing real unit vector whose one-sided bulk Hessian contribution is at most `-(h^2/320000)*n/2`.

## Definitions and hypotheses

- `G : SimpleGraph V`, with a finite vertex type and positive real vertex count.
- The row is computed with adjacency weights exactly zero or one. It does not assume a weighted template or a supplied spectral inequality.
- `Clustered` uses actual angle-quotient phase equality, saturated circular arcs, cardinality bounds, and a centered mean bounded by `alpha/2`. This is the stronger mean bound delivered by the quantitative clustering step.
- The equilibrium input is the original one-vertex sum of neighbor sines, and follows from `localMin_equilibrium`.
- `0 < h <= 1/4`, and all four error parameters lie in `[0, h^2/30720000]`.
- Internal degree normalization is `(minDegree+1)/n`. `rowWeight_mass` accounts for the extra one exactly: an exceptional vertex contributes no self-edge and lies in the exceptional set.

## Dependency chain

1. `Exceptional.lean`: quantitative ideal quadrant gap, explicit unit-vector minimization, and exact bounded pair repair.
2. `IdealGlobal.lean`: all signs and genuine circular separation. Canonical angle representatives prove the required absolute sine/cosine bounds. Coordinate sign changes replace sector permutations.
3. `Repair.lean`: exact four-weight repair, preceded by scaling an enlarged quarter box. The L1 movement is bounded by `4*rho + sqrt(2)*abs(imbalance)`.
4. `Perturbation.lean`: actual sine/cosine Lipschitz estimates, unit-vector tangent perturbation, finite weighted row sums, and the weight-movement cost bound.
5. `ApproximateIdeal.lean`: approximate weights yield a genuinely negative ideal cost after the explicit repair.
6. `RowWeights.lean`: graph degree and cardinality estimates, phase identities modulo a turn, equilibrium imbalance, the actual graph-row perturbation estimate, and theorem H.

## Differences from the analytic presentation

The formal quadrant proof uses `Xi <= (5/2)*(s+c)` and retains the coefficient multiplying the total mass. It obtains a positive error of at least `1/64`; after coordinate division the squared gap is at least `m^2/16384`. This is stronger than the `m^2/40000` needed for the stated kappa, despite the looser bound on Xi.

The tangent perturbation uses its exact two-dimensional determinant identity. The squared-distance error is at most `3*abs(t)`, and the cosine-weighted error is therefore at most `7*abs(t)`. The public bound retains the manuscript's weaker `9*abs(t)`.

No source-paper inequality is imported as an axiom in this chain. The proofs use Lean/mathlib real analysis, finite sums, exact algebra, and classical choice. The project-wide axiom audit is maintained separately.
