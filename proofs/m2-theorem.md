# Explicit upper bound: assembly proof

Draft 1, 2026-11-26. Full independent mathematical review PASS (`m2-theorem-review.md`) and separate statement audit PASS (`m2-statement-review.md`). Individual lemma reviews are separate files. No formalization or human review is claimed.

## Exact target

Let G be a finite simple undirected unweighted graph on n>=2 vertices. Write delta for its minimum degree. If

    delta/(n-1) >= 3/4 - 2^(-601),

then every local minimum on (R/2pi Z)^n of

    E_G(theta) = -sum_{uv in E(G)} cos(theta_u-theta_v)

is fully synchronized. Degenerate local minima are included. Thus, for the local-minimum definition in the mission,

    mu_c <= 3/4 - 2^(-601).

No claim about almost-everywhere convergence of the dynamical system is made. This is an explicit constant extraction from the qualitative upper-bound proof of Lepsveridze–Zhang, [arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1), not a determination of the exact threshold.

## Parameters and dependencies

Use the internal normalization nu=(delta+1)/n and choose

    h=2^(-6),        rho=alpha=beta_0=2^(-40),
    epsilon=2^(-43), gamma=2^(-298),
    eta_cl=2^(-600), eta=2^(-601),
    c=1/4, C=22, q_0=23/32,
    kappa=h^2/320000=1/1310720000,
    tau_0=kappa/96=1/125829120000.

Dependencies:

1. A (`m2-order-parameters.md`): for e<=1/64, nonsynchronized local minima with nu>=3/4-e satisfy 2|rho_1|^2+|rho_2|^2<=(33/4)e. In particular e<=min(1/64,t^2/16) gives |rho_1|,|rho_2|<t. Source inputs are Proposition 1, Lemma 2 and equation (9), with their hypotheses checked there.
2. B/C (`m2-clustering.md`): for 0<h<=1/4 and positive rho,alpha,beta, set epsilon=min(1/16,h/2,rho/4,beta/8,alpha/8). Then gamma=epsilon^6/2^40 and eta_cl=gamma^2/16 guarantee (h,rho,alpha,beta) clustering of every nonsynchronized local minimum with nu>=3/4-eta_cl. Source Lemma 1 is the only additional source estimate used.
3. Bulk (`m2-bulk.md`): under the stated clustering and equilibrium hypotheses, h<=1/32 and alpha<=h/2 imply

       Q_BB <= [-c+C(rho+eta)]n^2 sigma^2 + C*n^2*alpha*b,

   with b the actual exceptional fraction, c=1/4,C=22.
4. Exceptional (`m2-exceptional.md`): h<=1/4 and eta,rho,alpha,b<=tau_0(h) imply that for each exceptional u there is |z_u|=1 such that Q_{u,B}<=-kappa*n/2.

The chosen epsilon is exactly the minimum in C; gamma=epsilon^6/2^40 and eta_cl=gamma^2/16 give the displayed powers. All parameters are positive rational numbers. The exact-rational ledger in `../certify/m2_constants.py` records and checks every numerical comparison used below; it checks constants, not the general analytic lemmas.

## Proof

### 1. Normalize without losing finite-size terms

For 0<=delta<=n-1,

    nu - delta/(n-1) = (n-1-delta)/(n(n-1)) >= 0.

Hence the target hypothesis implies nu>=3/4-eta. Suppose for contradiction that theta is a nonsynchronized local minimum. The equilibrium equations hold and its Hessian is PSD. Equivalently, for every complex test function F on V,

    Q_VV(F)=sum_{u,v} w_uv cos(theta_u-theta_v)|F(u)-F(v)|^2 >= 0.

This follows by adding the real and imaginary quadratic forms. The sum is ordered; w_uu=1 may be added without changing any term.

### 2. Cluster, retaining the actual exceptional fraction

Because eta<=eta_cl, C gives clustering after one global rotation with h,rho,alpha,beta_0 as displayed. Let B_j be the four disjoint bulk sets, B their union, and X=V\B. Let b=|X|/n, so 0<=b<=beta_0. Replacing the allowed exceptional bound beta_0 by b leaves every clustering condition true. Write t_v for the centered offset and n*sigma^2=sum_{v in B}t_v^2.

All hypotheses for the bulk lemma hold: h=1/64<1/32, alpha<=h/2 and nu>=3/4-eta. Define F(v)=i^j(1+it_v) on B_j. Since eta,rho,alpha,b<=tau_0, the exceptional lemma supplies a unit value F(u)=z_u for every u in X. These choices are made independently; their mutual interactions are bounded in the next step.

### 3. Full Hessian test forces exact clustering

By symmetry, Q_BX=Q_XB. Summing the individual exceptional estimates yields 2Q_XB<=-kappa*b*n^2. Since |F(u)|=1 for u in X, the ordered exceptional block satisfies Q_XX<=4b^2n^2. Combining with the bulk estimate gives

    0 <= Q_VV
      <= [-1/4+22(rho+eta)] n^2 sigma^2
         + n^2*b*(22alpha-kappa+4b).

For the chosen rational parameters,

    1/4-22(rho+eta) >= 1/8,
    kappa-22alpha-4beta_0 >= kappa/2.

Therefore

    0 <= Q_VV <= -(1/8)n^2 sigma^2 -(kappa/2)n^2 b.

Both sigma^2 and b are nonnegative, and the coefficients are strictly positive. Thus sigma=0 and b=0. All vertices lie in the four bulk sets and all centered offsets vanish. A second global rotation removes their common mean offset, leaving theta_v=j*pi/2 on B_j.

### 4. Eliminate the degenerate quarter-turn configuration

This is source Lemma 11, reproduced here to make the local-minimum requirement explicit. Test the Hessian with F(v)=i^j on B_j. Same-cluster differences vanish, adjacent cosine weights are zero, and opposite edges contribute negatively. Thus Q_VV=-4 sum_opp w>=0 forces every opposite edge absent (the opposite sum counts both orientations).

Equilibrium at u in B_j now says deg_{B_(j-1)}(u)=deg_{B_(j+1)}(u). If m_j counts the unordered edges between B_j and B_(j+1), summing over u gives m_(j-1)=m_j. All four numbers equal some m>=0.

Rotate B_0 by t and B_1 by -t, leaving B_2 and B_3 fixed. Within-cluster energies are unchanged and opposite edges are absent. The exact energy difference is

    m[2sin(t)-sin(2t)] = 2m sin(t)[1-cos(t)].

If m>0 this is negative for arbitrarily small negative t, contradicting local minimality. Hence m=0. Every edge lies within one B_j, and consequently

    delta <= max_j(|B_j|-1),
    nu=(delta+1)/n <= max_j |B_j|/n <= 1/4+rho.

But the rational parameters satisfy 3/4-eta>1/4+rho, contradicting nu>=3/4-eta. This proves the theorem for every n>=2.

## Claim and review boundary

The proof uses necessary first/second-order conditions and a final cubic descent. It never equates PSD with a local minimum. It works with the mission's finite simple unweighted graph convention, retains all finite-n terms, and does not rely on weighted-template certificates or floating-point searches.

The deliverable is an explicit positive constant in an already established qualitative theorem. The constant is deliberately conservative, and no priority claim about explicit constants or novelty claim about the original proof strategy is made. Each auxiliary proof has its own review file. A separate final reviewer independently checked all four proofs, their interfaces and the complete statement without reading the prior verdicts; the full review passed. Will has not independently reviewed these key steps. AI assistance covered proof extraction, explicit estimates, assembly and separate checking; this is not a Lean proof or cross-model-family verification.
