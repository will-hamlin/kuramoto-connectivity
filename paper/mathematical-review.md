> Historical manuscript review from November 26, before the Lean formalization. The November 28 formal verification is documented in [the public verification report](../docs/verification.md). Statements below about the absence of formalization describe the earlier draft.

# Mathematical manuscript translation audit

**Verdict: PASS.** Date: 2026-11-26. This verdict applies to `paper/explicit-kuramoto-bound.tex` with SHA-256:

`56941231EB8A1624F3E26EDA52D0A3E8E97C85DA5DBF09EE496A820777BFB174`

The writer confirmed this source was frozen, and I independently checked its hash. The verdict is an AI mathematical audit of the manuscript's translation and compression of the reviewed proofs. It is not a human endorsement, a formal verification, or an audit of PDF typography.

## Scope and comparison

I compared the manuscript's main theorem, auxiliary statements, compressed proofs, constants, assembly, and disclosure with `proofs/m2-theorem.md`, `proofs/m2-order-parameters.md`, `proofs/m2-clustering.md`, `proofs/m2-bulk.md`, and `proofs/m2-exceptional.md`. The underlying analytic arguments had already received my independent complete review in `proofs/m2-theorem-review.md`; this audit checks whether their translation into the manuscript preserves the proof and its limits. No numerical graph search or broad numerical test was used. I did not edit the TeX source.

The theorem retains exactly the requested graph class, n >= 2, minimum-degree normalization delta/(n-1), eta = 2^(-601), and quantification over every local minimum, including degenerate minima. The definition of mu_c uses the same graph class and the local-minimum property. The proof's internal normalization remains nu=(delta+1)/n, with the exact nonnegative finite-size difference shown in the assembly.

## Corrections identified and resolved

The initial manuscript omitted three domain qualifications present in the expanded arguments. I reported them to the root agent; the writer restored them, and I checked the final text:

1. The order-parameter lemma's consequence now explicitly quantifies over t > 0. This is needed for the strict comparison 3t/4 < t.
2. The bulk lemma now explicitly assumes eta >= 0. This preserves the sign condition used when replacing 8eta by 22eta.
3. The clustering convention and wrapper now specify 0 < h <= 1/4. This ensures epsilon > 0 and permits application of the four-arc lemma.

These were statement-domain omissions in the compressed version. The main theorem's chosen parameters already satisfied all three. No unresolved correction remains in the final source.

## Mathematical content retained

**Order parameters.** The source estimates retain their local-minimum hypothesis and the correct loop-inclusive normalization. The manuscript includes the connectedness argument, local-field positivity, semicircle argument, legitimate squaring, full polynomial expansion, and bounds giving (33/4)e. It does not silently replace local minima by equilibria in a source result requiring stability.

**Clustering.** The proof preserves the unordered complement-edge convention, defect sum, antipodal pruning threshold, removed-edge factor, good-vertex deficit bound, and construction of the first opposite pair. It retains the second-order-parameter estimate on the remaining vertices and the explicit excluded fractions needed to find the second pair. The disjointness and finite-n existence arguments are present. The wrapper defines the bulk sets as full closed arcs, supplies both cluster-mass bounds, bounds the actual exceptional count, and controls both raw and centered offsets. Its epsilon, gamma, and eta_cl agree with the expanded proof.

**Bulk estimate.** The ordered same/opposite and singly counted adjacent conventions are stated. The manuscript retains |Delta| <= 2h, the second/third/fourth moment sum bounds, global trigonometric remainders, equilibrium cancellation with the actual exceptional fraction, and the complete five-term quadratic-form expansion. Its compressed list of five upper bounds follows from the preceding estimates and keeps all signs and factors. The four-cycle identity and missing-adjacent-neighbor subtraction are included. The positive opposite-edge coefficient is established before that term is dropped. The endpoint error 27/128 and constants c=1/4, C=22 are unchanged. No essential quantitative step has been replaced by an unspecified constant or an asymptotic assertion.

**Exceptional vertices.** The ideal lemma keeps the sector restriction, q_0=23/32, explicit gap above 1/sqrt(2), exact identity 2(r-R), and the quantitative e=R^2-r^2 argument. The bounds on s,c and R+r retain the margin kappa=h^2/320000. The perturbed argument includes bulk mass and approximate balance, weight scaling, feasible exact balance repair with its L1 cost, repaired mass, and the exceptional phase-domain check. It retains the test-value/cosine perturbation cost and tau_0=kappa/96. The compact pair-repair explanation is sufficient: the chosen pair can move monotonically in the direction of the target difference within its coordinate box, and the movement equals the difference change. No compactness argument has been reintroduced.

**Assembly and degeneracy.** All parameter powers and rational denominators match the reviewed proof. The manuscript retains actual b=|X|/n throughout the bulk error and assembly, and explains why an external upper bound would not suffice there. The factor two for cross interactions and the exceptional-exceptional bound are correct. Its two rational margins give exact vanishing of both sigma and b. The remaining Hessian test eliminates opposite edges, equilibrium equalizes the four adjacent-edge counts, and the displayed exact cubic energy difference gives descent for arbitrarily small negative t when m>0. The m=0 degree contradiction completes the argument. No assertion that PSD alone implies local minimality is made.

## Attribution, added context, and disclosure

The manuscript attributes the qualitative upper bound and overall method to Lepsveridze–Zhang and describes its contribution as conservative explicit constant extraction. It makes no priority claim for the qualitative theorem, no claim to determine mu_c, and no claim of optimality for eta. Both the abstract and final scope section exclude an almost-everywhere dynamical convergence conclusion.

The historical statement about O'Keeffe's lower bound beyond 11/16 is supported by the [primary arXiv abstract](https://arxiv.org/abs/2610.21271v1); it is presented as prior work rather than a theorem proved here. The new motivational sentence about a six-oscillator phase reduction for hexapod gait transitions agrees with the [Namura–Nakao primary abstract](https://arxiv.org/abs/2404.17139). The manuscript explicitly states that it establishes no robotic-control or biological result. Neither addition is used in the proof.

The author line says the draft was prepared for Will and human review is pending. The disclosure identifies AI involvement in proof design, derivation, source extraction, manuscript preparation, and separate reviews; distinguishes AI review from human endorsement; states that there is no Lean formalization or claimed cross-model-family verification; and states that Will has not reviewed or approved the mathematics. It also states that the document has not been submitted for publication. The ledger is correctly described as checking 36 arithmetic comparisons and a symbolic polynomial identity, not as proving the analytic lemmas.

The final source preserves the reviewed theorem and supplies a complete compressed proof within the stated cited-source dependencies. No additional mathematical correction is required.
