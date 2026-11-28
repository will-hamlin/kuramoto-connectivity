# Independent review of the M2 bulk lemma

Reviewed artifact: `proofs/m2-bulk.md`, draft 1, equations (B0)–(B36).

Verdict: **PASS as an auxiliary bulk lemma under its stated hypotheses.** I found no mathematical flaw, missing hypothesis, sign error, counting error, or invalid constant estimate. The claimed constants

\[
h_0=1/32,\qquad c=1/4,\qquad C=22
\]

are valid, including the endpoint \(h=h_0\). This verdict does **not** certify a complete M2 argument or a global synchronization theorem.

## Scope and independence

I first checked the proof's structure, then independently rederived its identities and inequalities. I read no other local proof file and used no prior prover reasoning. I also checked the corresponding test function, counting conventions, and cancellation identities against [Lepsveridze–Zhang, arXiv:2608.20010v1, Section 4](https://arxiv.org/html/2608.20010v1#S4). That source comparison was a cross-check; the rational constants below were verified directly, rather than inferred from the source's unspecified constants. No numerical experiment is used as proof.

## Structural audit

The argument has a valid dependency chain:

1. Centering the offsets makes their sum zero and controls all pairwise square sums by \(n^2\sigma^2\).
2. Equilibrium converts the apparently linear adjacent-cluster term into quadratic terms and one exceptional-set remainder.
3. Explicit scalar inequalities control the expansion errors.
4. Cluster sizes give a negative coefficient for the complete adjacent-cluster comparison.
5. The degree hypothesis bounds missing adjacent edges by a density error plus present opposite edges. The negative opposite-edge term absorbs the latter.
6. Exact arithmetic gives the stated uniform constants.

Only equilibrium is used. Positive semidefiniteness is neither assumed nor silently used. Arbitrary phases on \(X\) are permitted. The proof does not require that \(B_j\) contain every vertex within the corresponding phase arc. Nonemptiness of \(B\), which is explicitly assumed, is sufficient for the centering definition. No additional smallness hypothesis on \(\rho\) or \(\eta\) is needed for the inequality itself.

## Detailed audit

### 1. Pair counts and centering

The four adjacent cluster blocks are \(01,12,23,30\); these represent each unordered adjacent-cluster vertex pair exactly once. The opposite blocks are \(02,13,20,31\), so each unordered opposite pair occurs twice. Same-cluster sums contain both orientations, and their diagonal summands vanish wherever used.

For symmetric summands the total ordered sum is therefore exactly

\[
\sum_{B\times B}=\sum_{\rm same}+2\sum_{\rm adj}+\sum_{\rm opp}.
\]

Set \(S=\sum_Bt_v^2=n\sigma^2\) and \(m=|B|\). Direct expansion, using \(\sum_Bt_v=0\), gives

\[
\sum_{u,v\in B}(t_u-t_v)^2=2mS.
\]

Consequently \(\sum_{\rm adj}\Delta^2\le mS\le n^2\sigma^2\). The exact equality \(\Delta_{uv}=x_u-x_v\) yields \(|\Delta_{uv}|\le2h\), independently of the separate estimate on \(t_v\). Multiplying by \(2h\) or \(4h^2\) proves both higher-power bounds in (B12).

Each vertex's square in \(\sum_{\rm adj}(t_u^2+t_v^2)\) is multiplied by the sizes of its two adjacent clusters. Their disjoint union is contained in \(B\), proving (B13). All factors in (B8)–(B13) are correct.

### 2. Equilibrium signs and the actual exceptional fraction

For an oriented adjacent pair \(u\in B_j,v\in B_{j+1}\), the sine in the equilibrium equation at \(u\) is \(-\cos\Delta_{uv}\). At \(v\), the corresponding sine is \(+\cos\Delta_{uv}\). Multiplication by \(t_u,t_v\) and addition thus gives

\[
(-t_u+t_v)w_{uv}\cos\Delta_{uv}
=-w_{uv}\Delta_{uv}\cos\Delta_{uv}.
\]

This also holds for the wraparound block \(30\), by periodicity. Same-cluster and opposite-cluster symmetrization gives, respectively, one half of the ordered \(w\Delta\sin\Delta\) sum with positive and negative signs. Hence the summed equilibrium equation is

\[
0=\tfrac12\sum_{\rm same}w\Delta\sin\Delta
-\sum_{\rm adj}w\Delta\cos\Delta
-\tfrac12\sum_{\rm opp}w\Delta\sin\Delta+R.
\]

Solving for the adjacent term gives exactly (B17), with **positive** \(R\) on its right side.

In fact the stated assumptions give the slightly stronger bound

\[
|R|\le |X|\alpha|B|
=\alpha b(1-b)n^2\le\alpha bn^2,
\qquad b=|X|/n.
\]

Thus the error really vanishes when \(X\) is empty; no independent exceptional-set allowance has been substituted. Replacing \(b\) by an upper bound \(\beta\) would yield a valid weaker lemma but would discard this useful exact dependence.

### 3. Scalar bounds and expansion

The four scalar bounds (B14) follow by integrating the respective derivative bounds \(1\), \(|s|\), \(s^2/2\), and \(s^2\), taking absolute values of integrals when the endpoint is negative. In particular,

\[
\Delta\sin\Delta\ge\Delta^2-\Delta^4/6\ge0,
\qquad
\cos\Delta\ge1-2h^2>0
\]

on the claimed range. The signs needed to discard negative terms are therefore justified.

Factoring out \(i^j\) from the adjacent test-function difference gives

\[
(1+it_u)-i(1+it_v)=(1+t_v)+i(t_u-1).
\]

Its squared modulus is \(2-2\Delta+t_u^2+t_v^2\), and the phase cosine is \(\sin\Delta\). Including the reverse orientation gives the factors \(4,-4,2\) in (B19). For opposite pairs the squared modulus is \(4+(t_u+t_v)^2\), with phase cosine \(-\cos\Delta\); these pairs are already ordered. The same-cluster term is \(\Delta^2\cos\Delta\). Thus the full expansion is exact.

The separate error coefficients are as follows:

| Source | Upper-bound contribution multiplying \(n^2\sigma^2\) |
| --- | --- |
| Replace \(\sin\Delta\) by \(\Delta\cos\Delta\) in the adjacent linear term | \((8/3)h\) |
| Replace \(\Delta\sin\Delta\) by its quadratic lower bound | \((8/3)h^2\) |
| Bound the adjacent \((t_u^2+t_v^2)\sin\Delta\) term | \(4h\) |

Equilibrium additionally supplies \(2\sum_{\rm same}\Delta^2\) and \(4\alpha bn^2\); the original same term supplies the third copy. The opposite term is at most \(-(4-8h^2)\sum_{\rm opp}w\). This reproduces (B24), including its total error \((20h/3+8h^2/3)n^2\sigma^2\).

### 4. Cluster-size comparison

Writing \(m_j=|B_j|\), direct pairwise expansion gives

\[
\sum_{\rm same}\Delta^2=2\sum_jm_jS_j-2\sum_jT_j^2,
\]

\[
\sum_{\rm adj}\Delta^2
=\sum_j(m_{j-1}+m_{j+1})S_j-2\sum_jT_jT_{j+1}.
\]

The cluster-size bounds therefore give the coefficient

\[
3(1/2+2\rho)-4(1/2-2\rho)=-1/2+14\rho.
\]

The terms left over are \(-6\sum_jT_j^2+8\sum_jT_jT_{j+1}\). Since the total \(T_j\) sum is zero,

\[
\sum_jT_jT_{j+1}=(T_0+T_2)(T_1+T_3)=-(T_0+T_2)^2\le0.
\]

Both remaining terms are nonpositive. Equation (B28) follows without an omitted error or sign change.

### 5. Missing adjacent edges and opposite-edge absorption

Let \(d_{\rm adj}^{\rm miss}(u)\) denote the number of missing neighbors in the two adjacent clusters, and \(d_{\rm opp}(u)\) the number of present neighbors in the opposite cluster. The diagonal convention gives the exact complement count

\[
\sum_{v\in V}(1-w_{uv})=n-1-\deg(u)
\le(1/4+\eta)n.
\]

The missing neighbors in the opposite cluster number \(|B_{j+2}|-d_{\rm opp}(u)\). They are disjoint from the missing adjacent neighbors. Subtracting them from the total complement bound gives

\[
d_{\rm adj}^{\rm miss}(u)\le(\eta+\rho)n+d_{\rm opp}(u).
\]

There is no assumption about missing neighbors in \(X\) or the same cluster: their counts are simply nonnegative and may be discarded.

Because adjacent pairs are counted once, charging \(\Delta^2\le2t_u^2+2t_v^2\) to the two endpoints gives exactly

\[
M\le2\sum_{u\in B}t_u^2d_{\rm adj}^{\rm miss}(u)
\le2(\eta+\rho)n^2\sigma^2
+2(h+\alpha)^2\sum_{\rm opp}w.
\]

The last opposite sum is ordered, just as the endpoint sum is. No additional factor of two belongs there. Multiplication by four supplies \(8(\eta+\rho)\), producing the coefficient \(-1/2+22\rho+8\eta\) in (B32).

The opposite-edge coefficient to be discarded is indeed positive:

\[
4-8h^2-8(h+\alpha)^2
\ge4-26h^2
\ge4-26/1024=2035/512>0.
\]

### 6. Final constants

The error is increasing in \(h\ge0\), and at the endpoint

\[
\frac{20}{3}\frac1{32}+\frac83\frac1{1024}
=\frac5{24}+\frac1{384}=\frac{27}{128}.
\]

The resulting coefficient is \(-1/2+27/128=-37/128\). Therefore the independently verified stronger conclusion is

\[
Q_{B\times B}(F)
\le(-37/128+22\rho+8\eta)n^2\sigma^2
+4n^2\alpha b.
\]

Passing to (B6) uses only nonnegativity of \(\eta,\alpha,b\) and \(-37/128\le-1/4\). There is a margin of \(5/128\) in the negative constant. All displayed fractions are correct.

## Finite-n normalization and original energy

For the original density \(\mu_*:=\delta(G)/(n-1)\), valid because \(n\ge2\), the lemma's density satisfies the exact identity

\[
\nu(G)=\frac{\delta(G)+1}{n}
=\mu_*+\frac{1-\mu_*}{n}\ge\mu_*.
\]

More explicitly, the requested hypothesis \(\mu_*\ge3/4-\eta\) implies

\[
\nu(G)\ge3/4-\eta+\frac{1/4+\eta}{n}
\ge3/4-\eta.
\]

Thus the lemma applies with the **same** \(\eta\), with a favorable finite-n correction. No asymptotic passage or additive \(1/n\) loss is necessary. This implication is the relevant direction; the two density definitions should not be called equal.

For the specified energy \(-\sum_{\{u,v\}\in E}\cos(\theta_u-\theta_v)\), the real Hessian quadratic form is the corresponding unordered edge sum of \(\cos(\theta_u-\theta_v)(f_u-f_v)^2\). The ordered complex quadratic form is twice the sum of this real Hessian form applied to \(\Re F\) and \(\Im F\). Its sign is therefore consistent with the local-minimum condition, and the bookkeeping loops contribute zero. This checks compatibility only; the bulk proof itself does not use Hessian positivity.

## Flaws, limitations, and assembly obligations

**Mathematical flaws requiring correction: none found.** No change to `m2-bulk.md` is needed for the stated bulk conclusion.

The following are boundaries of the verified result, rather than defects:

- The clustering hypotheses, including the two \(\alpha\) bounds, are inputs and have not been established by this lemma or this review.
- A bulk restriction need not have a nonnegative bulk quadratic form at a local minimum. A later argument must handle the full test function and all exceptional-vertex contributions before using Hessian positivity.
- The exact dependence on \(b=|X|/n\) must be retained wherever disappearance of the exceptional error is required.
- When \(\sigma=0\) and \(b=0\), (B6) supplies only a nonpositive bound, not strict negativity. Any exclusion of the remaining degenerate configuration requires a separate argument.
- This review proves no explicit global density improvement \(\eta>0\) and certifies no other M2 component.

AI assistance: this independent verifier rederived and audited the bulk lemma and wrote this review. No claim of human review is made.
