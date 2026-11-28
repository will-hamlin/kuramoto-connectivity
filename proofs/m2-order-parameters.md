# A: explicit order-parameter estimate

Draft 1, 2026-11-26. Independent review approved the lemma; see `m2-order-parameters-review.md`. This is an auxiliary lemma, not a completed M2 theorem.

Source inputs: Lepsveridze–Zhang, [arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1), Proposition 1, Lemma 2 and equation (9). The estimate below replaces the compactness step in their Lemma 3. Internal connectivity is nu=(delta+1)/n. The final mission uses delta/(n-1).

## Algebraic statement

Suppose 0<=e<=1/64, 0<=a<=1/4+e, 0<=b<=1, the square root is real, and

    1-2a^2+b^2 <= sqrt(16(1/4+e)^2-8a^2(1-b)).

Then

    2a^2+b^2 <= (33/4)e <= 9e.

Consequently a,b<=3 sqrt(e). For every t>0, the explicit choice

    f_A(t) = min(1/64, t^2/16)

ensures a,b<t when e<=f_A(t).

## Proof

We have a<=17/64, so 1-2a^2+b^2>=1-2(17/64)^2>0. Squaring the assumed inequality is therefore legitimate. Subtracting the squared left side from the radicand gives exactly

    0 <= 8e+16e^2 -4a^2+8a^2 b-2b^2+4a^2 b^2-4a^4-b^4.

**Finite-error version of the source's inequality.** Since 8b<=2+8b^2 (equivalently 8(b-1/2)^2>=0), the last expression is at most

    8e+16e^2 -2a^2+(12a^2-2)b^2-4a^4-b^4.

Now 12a^2<=12(17/64)^2=867/1024<1. Dropping the nonpositive fourth powers and enlarging the b^2 coefficient to -1 proves

    2a^2+b^2 <= 8e+16e^2 <= (33/4)e.

This also proves a,b<=3 sqrt(e). If e<=t^2/16 then a,b<=3t/4<t, for every t>0, including the e=0 case. No limiting argument is used.

## Graph application and source hypotheses

Let G be finite simple with n>=2 and nu>=3/4-e, where 0<=e<=1/64. Then nu>1/2, so G is connected: otherwise a smallest component has at most n/2 vertices and gives delta+1<=n/2. Let theta be a nonsynchronized local minimum, including a possibly degenerate one. The equilibrium equations and PSD Hessian follow as necessary conditions.

Add self-loops in the algebra only; energy is unchanged. The diagonal stability test gives the local field r_u>=1/n>0. After rotating rho_1 to the nonnegative real axis, its distance to r_u exp(i theta_u) is at most 1-nu. If |rho_1|>1-nu, all phases have positive cosine. Source Lemma 2 then forces synchronization on the connected graph, a contradiction. Hence a=|rho_1|<=1-nu<=1/4+e. Also b=|rho_2|<=1 by the triangle inequality.

Source Proposition 1 applies at the lower connectivity parameter 3/4-e and supplies the algebraic hypothesis. It follows that every such nonsynchronized local minimum satisfies 2|rho_1|^2+|rho_2|^2<=(33/4)e. In particular e<=f_A(t) gives both order parameters strictly below t.

## Scope

This supplies explicit constants for one auxiliary step of the existing proof. It does not alone provide an explicit eta for global synchronization. Source attribution covers the input inequalities and the underlying qualitative method; the explicit constants and finite-error estimate above were derived with AI assistance. No human proof review is asserted.
