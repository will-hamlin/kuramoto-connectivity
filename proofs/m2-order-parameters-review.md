# Independent mathematical review of auxiliary lemma A

Date: 2026-11-26. Reviewed artifact: `m2-order-parameters.md`, Draft 1. **Verdict: APPROVE the mathematical statement and graph application as an auxiliary lemma.** There is one minor attribution/wording issue described below; no mathematical correction is required. This does not establish M2 or any explicit global-synchronization improvement.

Scope: the draft and its stated original finite simple graph Kuramoto setting were reviewed. The cited [Lepsveridze–Zhang source, arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1) was checked for Proposition 1, Lemma 2, equation (9), and the corresponding definitions. No search code, numerical candidates, or prover reasoning was consulted.

## Pass 1: structural correspondence

The source energy differs from `-sum_edges cos(theta_u-theta_v)` by the constant number of edges. Thus the local minima, equilibrium equations, and Hessian are identical. A local minimum, even a degenerate one, has zero gradient and positive semidefinite Hessian; strict positivity modulo rotation is not needed for A.

The draft uses the source normalization nu=(delta+1)/n correctly. It does not identify this with the mission normalization delta/(n-1). For n>=2 their exact relationship is

    nu = delta/(n-1) + (1-delta/(n-1))/n.

For any finite graph with nu>1/2, a disconnected graph would have a smallest component of size m<=n/2. Every vertex there has degree at most m-1, giving delta+1<=m<=n/2, a contradiction. Here nu>=3/4-1/64=47/64>1/2, uniformly for every n>=2. No large-n assumption is used.

After adding algebraic self-loops, the local field has real coefficient

    r_u = (1 + sum_{v adjacent to u} cos(theta_u-theta_v))/n >= 1/n > 0.

The inequality is exactly the diagonal Hessian test for the original graph. Equilibrium gives the complex local-field identity. The complement contains at most n-(delta+1) terms, so after rotating rho_1=a>=0,

    |a-r_u exp(i theta_u)| <= 1-nu.

If a>1-nu, taking real parts gives r_u cos(theta_u)>=a-(1-nu)>0 at every vertex. All phases then have representatives in the open interval (-pi/2,pi/2). At a maximal phase every neighbor contributes a nonnegative sine to the equilibrium equation; a zero sum forces all such neighbors to share the maximum. Connectedness propagates equality across the graph. This independently recovers the half-circle argument and the bound a<=1-nu. When a=0 the desired bound already holds, so choosing a rotation has no exceptional case.

The source proposition allows a lower connectivity parameter mu with nu>=mu. Substituting mu=3/4-e is within [0,1] and gives precisely the stated radical inequality. The triangle inequality gives 0<=b=|rho_2|<=1. Thus every hypothesis of the algebraic lemma follows in the claimed graph application. These source statements agree with [Proposition 1, Lemma 2, and equation (9)](https://arxiv.org/html/2608.20010v1).

## Pass 2: independent algebra and endpoint checks

Write L=1-2a^2+b^2 and R=16(1/4+e)^2-8a^2(1-b). The hypotheses give

    a <= 17/64,
    L >= 1-2(17/64)^2 = 1759/2048 > 0,
    R >= 0.

Consequently L<=sqrt(R) implies L^2<=R without a sign ambiguity. Direct expansion gives

    L^2 = 1-4a^2+2b^2+4a^4-4a^2 b^2+b^4,
    R   = 1+8e+16e^2-8a^2+8a^2 b,

and hence

    0 <= R-L^2
      = 8e+16e^2-4a^2+8a^2 b-2b^2
        +4a^2 b^2-4a^4-b^4.

The inequality 8b<=2+8b^2 is equivalent to 8(b-1/2)^2>=0, valid for every real b. Multiplying by a^2>=0 and collecting coefficients bounds this expression above by

    8e+16e^2-2a^2+(12a^2-2)b^2-4a^4-b^4.

The exact constant is

    12a^2 <= 12(17/64)^2 = 867/1024 < 1.

Because b^2>=0, replacing its coefficient by -1 only increases the upper bound. Dropping -4a^4-b^4 also increases it. Therefore

    0 <= 8e+16e^2-2a^2-b^2,
    2a^2+b^2 <= 8e+16e^2 <= (8+1/4)e = (33/4)e.

The last step includes e=0 and uses 16e^2<=e/4 for 0<=e<=1/64. Since 33/4<9, both a and b are at most 3sqrt(e). More sharply, the proof gives a<=sqrt(33/8)sqrt(e) and b<=sqrt(33/4)sqrt(e), but these improvements are unnecessary.

For every t>0 and 0<=e<=min(1/64,t^2/16), one has sqrt(e)<=t/4, so

    a,b <= 3t/4 < t.

This is a strict conclusion even at e=f_A(t), including when the minimum selects 1/64. If e=0, the quadratic estimate forces a=b=0<t. No compactness, limit passage, hidden sufficiently-small condition, or finite-n exception is needed.

## Minor issue and permitted use

The label **Original quantitative step** is potentially misleading: the inequality 8b<=2+8b^2 and the ensuing coefficient rearrangement already occur in the source's Lemma 3 proof. The finite-e bound with these explicit constants and the displayed f_A are the quantitative contribution in this draft. Replacing that label with **Quantitative estimate** would avoid implying novelty for the inherited algebraic maneuver. This is an attribution clarification, not a mathematical defect.

Auxiliary A is safe to use downstream with its stated assumptions, constants, and normalization. A later B or final theorem must still independently justify its own estimates and any conversion to the mission connectivity. This review makes no claim about such later arguments and is not human proof review or formal proof-assistant verification.
