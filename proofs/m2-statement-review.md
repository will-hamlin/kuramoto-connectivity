# M2 independent statement and interface review

2026-11-26. **Statement audit passes, conditional on the analytic dependencies and assembly being correct.** This is not a full-proof verification, human approval, formal proof, publication, or novelty certification. A separate reviewer is responsible for the mathematical proof verification. No other reviewers' verdicts were used to reach this statement verdict.

Reviewed: `m2-theorem.md` (Draft 1), the statements and assembly interfaces in `m2-order-parameters.md`, `m2-clustering.md`, `m2-bulk.md`, and `m2-exceptional.md`, the corrected M2 definition in `../notes/statement-audit.md`, and `m2-plan.md`. The original mission requirement audited here is an explicit eta>0 yielding mu_c<=3/4-eta for the mission's finite-graph, local-minimum threshold. The corrected proposed target additionally specifies an all-size, closed-endpoint sufficient theorem. No M1 result is inferred from M2.

## Exact target correspondence

| Required item | Draft statement | Assessment |
|---|---|---|
| One explicit positive constant | eta=2^(-601) | Exact rational, independent of graph, n, phase or proof execution; 0<eta<3/4. No floating approximation is needed. |
| Every finite size | Finite graph on n>=2 vertices | No sufficiently-large-n qualification or exceptional finite-size list. |
| Graph class | Simple, undirected, unweighted | Matches mission. Analytical diagonal loops are declared bookkeeping only. |
| Degree parameter | delta/(n-1)>=3/4-2^(-601) | Matches mission exactly, with a non-strict premise at the endpoint. |
| Energy | -sum over edges cos(theta_u-theta_v), on (R/2pi Z)^n | Matches the unordered-edge convention. The additive constant in the source energy does not affect minima. |
| States excluded | Every nonsynchronized local minimum, including degenerate ones | Matches mission; not restricted to positive-Hessian minima or isolated states. |
| Synchronization | Full phase synchronization | Under the corrected definition, all vertex phases agree modulo 2pi, not merely within components or in frequency. |
| Dynamical scope | Explicitly excludes an almost-everywhere convergence claim | Correctly separates landscape and dynamical definitions. |
| Critical threshold conclusion | mu_c<=3/4-2^(-601) | Follows if the displayed universal graph theorem is proved: its threshold is then an element of the defining set, so the infimum is no larger. |

The draft's graph theorem is at least as strong as the corrected M2 requirement. It does not silently change the target to an asymptotic theorem, a weighted-graph statement, an existence-only eta, or the absence of strictly stable equilibria.

## Finite-size normalization

The assembly explicitly defines its internal nu=(delta+1)/n and proves

    nu - delta/(n-1) = (n-1-delta)/(n(n-1)) >= 0.

All denominators are positive for n>=2 and 0<=delta<=n-1 holds for every graph in the target class. Thus the target premise implies the internal premise with the same eta, with no loss or n-dependent adjustment. The first auxiliary graph application obtains connectedness from nu>1/2; connectedness is not added to the target hypothesis.

The concluding contradiction retains

    delta <= max_j(|B_j|-1),
    (delta+1)/n <= max_j |B_j|/n <= 1/4+rho < 3/4-eta.

There is no omitted additive 1/n term. The bookkeeping loops do not enter the final simple-graph degree. The clustering interface is explicitly finite-size and its cardinality arguments do not introduce an n>=N premise. Accordingly the all-n transfer is correctly stated; no graph blow-up argument is needed.

**Notation correction for the manuscript:** the Stage 0 audit used nu=delta/n and mu_tilde=(delta+1)/n, whereas this proof uses nu=(delta+1)/n. The proof consistently defines its own nu, so this is not a mathematical flaw inside the assembly. A combined manuscript must standardize these names or explicitly identify the renaming to prevent confusing delta/n with (delta+1)/n.

## Auxiliary interfaces and circularity screen

- **A:** returns quantitative bounds on the first two order parameters from a nonsynchronized local minimum and a degree-deficit hypothesis. Its source inputs are named. Its conclusion is not global synchronization.
- **B/C:** returns four-cluster geometry, with explicit radius, mass and exceptional-size tolerances. The parameter function eta_cl=epsilon^12/2^84 is supplied. Clustering allows nonsynchronized configurations and is not a restatement of their nonexistence.
- **Bulk:** returns an explicit inequality for one block of a test quadratic form under equilibrium and clustering. It is uniform in n and retains the actual exceptional fraction b. The source's existential constants are not left as unspecified inputs.
- **Exceptional:** returns one unit test value per exceptional vertex and a quantitative negative contribution under explicit small-error conditions. It assumes equilibrium, not the final synchronization conclusion.

The assembly then uses local minimality only through necessary stationarity/PSD conditions until the final cubic descent. It does not assume that PSD suffices for local minimality. Replacing the permitted exceptional fraction beta_0 with b=|X|/n preserves the interface and is explicitly performed. This matters because a fixed error term involving beta_0 would not force the actual exceptional set to vanish.

The fixed schedule matches the interfaces at the statement level: h=2^-6 is within both h ranges; epsilon=2^-43 gives gamma=2^-298 and eta_cl=2^-600 by the displayed formulas; eta=2^-601<=eta_cl. All remaining numerical comparisons are separately listed in the assembly and constants ledger. This audit does not substitute ledger checks for proofs of A, B/C, Bulk or Exceptional and does not reverify their internal inequalities.

## Manuscript, human review and novelty boundaries

1. The intended mathematical contribution is an explicit constant extraction from the attributed qualitative Lepsveridze–Zhang result. The draft must not call this a new qualitative sub-3/4 theorem, an exact threshold determination, a sharp bound, or a dynamical synchronization theorem.
2. Whether this particular explicit bound or stronger explicit bounds already occur elsewhere is not settled by this audit. No current comprehensive novelty search was performed here. Do not describe it as the first explicit bound or claim publication priority without that additional evidence.
3. The theorem draft and four proof files are not yet a complete research manuscript. A manuscript should define the graph/phase/energy conventions and mu_c explicitly, include the quantitative dependencies or precise citations, unify normalization symbols, and distinguish the source strategy from the new estimates and constant selection.
4. For clarity, the manuscript should spell out “fully synchronized” as theta_u=theta_v modulo 2pi for every pair, and write the energy sum over unordered edges. These are editorial clarifications; the current draft's meaning is consistent with the corrected definition.
5. Will's instructions to continue or remove resource caps authorize further work. They do not establish that Will has checked, endorsed, or independently validated the proof. Existing AI lemma reviews are not human approval. The current assembly correctly states that no human review has occurred.
6. The recorded project review gate calls for Will to review the final key steps before paper claims or submission. This statement audit does not satisfy that gate. Keep the exact quantitative replacements for compactness, the assembly, and normalization available for that review, and preserve the AI-assistance disclosure. No external contact or submission is authorized by this review.

**Conclusion:** no blocking mismatch or hidden weakening of the M2 target was found. The fixed constant and graph quantifiers are appropriate, finite-size transfer is explicit, degenerate minima are addressed at the statement level, and the helper statements do not assume the desired result. Whether the assembled theorem is actually proved depends on the separate full-proof verification; whether it is ready for public research claims also depends on the remaining manuscript, novelty and human-review work.
