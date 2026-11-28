# Explicit bulk estimate for M2 — draft 1

Status: auxiliary bulk lemma approved by a fresh independent verifier; see `m2-bulk-review.md`. It establishes no global upper bound by itself. No numerical search, floating-point estimate, compactness argument, or unspecified constant is used below.

Source of the test-function strategy and identities: [Lepsveridze–Zhang, arXiv:2608.20010v1, Section 4, equations (14)–(22)](https://arxiv.org/html/2608.20010v1#S4). The explicit estimates and constants below are worked out here. The main quantitative refinement is to use the exact identity `t_u-t_v=x_u-x_v`, which gives the sharper bound `|t_u-t_v|<=2h`.

## Statement and complete hypotheses

Let G be a finite simple undirected graph on n>=2 vertices, and let theta be an equilibrium of its identical-frequency Kuramoto equations. Write w_uv for the adjacency matrix with **w_uu=1** added for bookkeeping. The loops contribute zero to equilibrium equations and quadratic forms. Suppose

\[
\nu(G):=\frac{\delta(G)+1}{n}\ge\frac34-\eta,
\qquad \eta\ge0.
\tag{B0}
\]

Let B_0,B_1,B_2,B_3 be disjoint vertex sets, let B be their union, assume B is nonempty, and let X=V\B. Indices on B_j are modulo four. Assume

\[
\left(\frac14-\rho\right)n\le |B_j|\le
\left(\frac14+\rho\right)n,\qquad \rho\ge0,
\tag{B1}
\]

and for v in B_j choose real offsets x_v satisfying

\[
\theta_v=\frac{\pi j}{2}+x_v\pmod{2\pi},\qquad
|x_v|\le h,\qquad 0<h\le\frac1{32}.
\tag{B2}
\]

Define

\[
\bar t=\frac1{|B|}\sum_{v\in B}x_v,\qquad
t_v=x_v-\bar t,\qquad
n\sigma^2=\sum_{v\in B}t_v^2,
\qquad b=\frac{|X|}{n}.
\tag{B3}
\]

Here b is the **actual** exceptional fraction, not merely an allowed upper bound. Suppose

\[
|\bar t|\le\alpha,\qquad
\sum_{v\in B}|t_v|\le\alpha|B|,
\qquad 0\le\alpha\le h/2.
\tag{B4}
\]

Set F(v)=i^j(1+it_v) for v in B_j and define the ordered-pair quadratic form

\[
Q_{B\times B}(F)=
\sum_{u,v\in B}w_{uv}\cos(\theta_u-\theta_v)
|F(u)-F(v)|^2.
\tag{B5}
\]

Then

\[
\boxed{
Q_{B\times B}(F)
\le \left(-\frac14+22(\rho+\eta)\right)n^2\sigma^2
       +22n^2\alpha b.}
\tag{B6}
\]

Consequently the requested constants can be taken to be

\[
\boxed{h_0=\frac1{32},\qquad c=\frac14,\qquad C=22.}
\tag{B7}
\]

The endpoint h=h_0 is included. If a clustering definition initially supplies |X|<=beta n, (B6) implies the weaker version with beta in place of b. For the final negativity argument retain b itself; using a positive external upper bound in the error term would lose the required factor |X|.

Only equilibrium is required here; positive semidefiniteness of the full Hessian is not used in this lemma.

## 1. Counting conventions and elementary estimates

Put Delta_uv=t_u-t_v=x_u-x_v. In this proof,

\[
\begin{aligned}
\sum_{\rm same}f(u,v)&=\sum_{j=0}^3\sum_{u,v\in B_j}f(u,v),\\
\sum_{\rm adj}f(u,v)&=\sum_{j=0}^3\sum_{u\in B_j}\sum_{v\in B_{j+1}}f(u,v),\\
\sum_{\rm opp}f(u,v)&=\sum_{j=0}^3\sum_{u\in B_j}\sum_{v\in B_{j+2}}f(u,v).
\end{aligned}
\tag{B8}
\]

Thus same and opposite count both orientations, while adjacent counts each unordered adjacent-cluster pair once. In particular, for a symmetric nonnegative summand f,

\[
\sum_{u,v\in B}f(u,v)
=\sum_{\rm same}f+2\sum_{\rm adj}f+\sum_{\rm opp}f.
\tag{B9}
\]

By (B2)–(B4),

\[
\sum_{v\in B}t_v=0,\qquad |t_v|\le h+\alpha,
\qquad |\Delta_{uv}|\le2h.
\tag{B10}
\]

Since the t_v sum to zero,

\[
\sum_{u,v\in B}\Delta_{uv}^2
=2|B|\sum_{v\in B}t_v^2
\le2n^2\sigma^2.
\tag{B11}
\]

Combining this with (B9) gives

\[
\begin{aligned}
\sum_{\rm adj}\Delta^2&\le n^2\sigma^2,\\
\sum_{\rm adj}|\Delta|^3&\le2h\,n^2\sigma^2,\\
\sum_{\rm adj}\Delta^4&\le4h^2n^2\sigma^2.
\end{aligned}
\tag{B12}
\]

Also, counting the two adjacent clusters incident to each vertex,

\[
\begin{aligned}
\sum_{\rm adj}(t_u^2+t_v^2)
&=\sum_{j=0}^3\sum_{u\in B_j}t_u^2
  (|B_{j-1}|+|B_{j+1}|)\\
&\le |B|\sum_{u\in B}t_u^2
\le n^2\sigma^2.
\end{aligned}
\tag{B13}
\]

For every real r the following global inequalities hold:

\[
\begin{aligned}
|\sin r|&\le |r|, &1-\cos r&\le r^2/2,\\
|\sin r-r|&\le |r|^3/6,
&|\sin r-r\cos r|&\le |r|^3/3.
\end{aligned}
\tag{B14}
\]

For completeness, integrate |cos s|<=1 to get the first inequality. Integrating the resulting |sin s|<=|s| gives the second. Integrating |cos s-1|<=s^2/2 gives the third. Finally the derivative of sin r-r cos r is r sin r, whose absolute value is at most r^2; integration gives the fourth. These arguments apply on either side of zero.

Therefore, for |r|<=2h<=1/16,

\[
0\le r\sin r\le r^2,\qquad
r\sin r\ge r^2-r^4/6,\qquad
\cos r\ge1-2h^2>0.
\tag{B15}
\]

The lower sign in the first inequality follows from the second one, since 1-r^2/6>0 on this range. No unspecified Taylor remainder is being used.

## 2. Equilibrium cancellation, with actual exceptional fraction

For u in B_j, equilibrium in the sign convention sum_v w_uv sin(theta_u-theta_v)=0 reads

\[
\begin{aligned}
0={}&\sum_{v\in B_j}w_{uv}\sin\Delta_{uv}
-\sum_{v\in B_{j+1}}w_{uv}\cos\Delta_{uv}
+\sum_{v\in B_{j-1}}w_{uv}\cos\Delta_{uv}\\
&-\sum_{v\in B_{j+2}}w_{uv}\sin\Delta_{uv}
+\sum_{v\in X}w_{uv}\sin(\theta_u-\theta_v).
\end{aligned}
\tag{B16}
\]

Multiply by t_u and sum over u in B. Symmetry of w and oddness of sine turn the same and opposite contributions into one-half of their ordered sums. For an adjacent pair u in B_j, v in B_{j+1}, the two vertex contributions combine to (t_v-t_u)w_uv cos Delta_uv. Consequently,

\[
\sum_{\rm adj}w\Delta\cos\Delta
=\frac12\sum_{\rm same}w\Delta\sin\Delta
 -\frac12\sum_{\rm opp}w\Delta\sin\Delta+R,
\tag{B17}
\]

where

\[
R=\sum_{u\in B}\sum_{v\in X}
t_uw_{uv}\sin(\theta_u-\theta_v),\qquad
|R|\le |X|\sum_{u\in B}|t_u|
\le n^2\alpha b.
\tag{B18}
\]

This is the only exceptional-vertex error in the bulk estimate.

## 3. Expand and bound the five bulk contributions

For a same-cluster pair, |F(u)-F(v)|^2=Delta_uv^2. For an adjacent pair oriented as in (B8), it equals

\[
(1+t_v)^2+(t_u-1)^2
=2-2\Delta_{uv}+t_u^2+t_v^2.
\]

Its phase cosine is sin Delta_uv and its two orientations contribute twice this expression. For an opposite pair the squared difference is 4+(t_u+t_v)^2 and the phase cosine is -cos Delta_uv. Thus exactly

\[
\begin{aligned}
Q_{B\times B}(F)={}&
\sum_{\rm same}w\Delta^2\cos\Delta
+4\sum_{\rm adj}w\sin\Delta
-4\sum_{\rm adj}w\Delta\sin\Delta\\
&+2\sum_{\rm adj}w(t_u^2+t_v^2)\sin\Delta
-\sum_{\rm opp}w\bigl(4+(t_u+t_v)^2\bigr)\cos\Delta.
\end{aligned}
\tag{B19}
\]

Use 0<=w_uv<=1 throughout. The first term is at most sum_same Delta^2. For the second, apply (B14), then (B17), (B15), (B18), and (B12):

\[
\begin{aligned}
4\sum_{\rm adj}w\sin\Delta
&\le4\sum_{\rm adj}w\Delta\cos\Delta
    +\frac43\sum_{\rm adj}|\Delta|^3\\
&\le2\sum_{\rm same}\Delta^2
    +4n^2\alpha b+\frac83h\,n^2\sigma^2.
\end{aligned}
\tag{B20}
\]

The discarded opposite contribution is nonpositive because Delta sin Delta>=0. The third term satisfies

\[
\begin{aligned}
-4\sum_{\rm adj}w\Delta\sin\Delta
&\le-4\sum_{\rm adj}w\Delta^2
      +\frac23\sum_{\rm adj}\Delta^4\\
&\le-4\sum_{\rm adj}w\Delta^2
      +\frac83h^2n^2\sigma^2.
\end{aligned}
\tag{B21}
\]

The fourth term is bounded above by its absolute-value bound, so (B10), (B13), and |sin Delta|<=|Delta| give

\[
2\sum_{\rm adj}w(t_u^2+t_v^2)\sin\Delta
\le4h\,n^2\sigma^2.
\tag{B22}
\]

Finally cos Delta is positive. Discarding the negative square term and applying (B15) yields

\[
-\sum_{\rm opp}w\bigl(4+(t_u+t_v)^2\bigr)\cos\Delta
\le-(4-8h^2)\sum_{\rm opp}w.
\tag{B23}
\]

Combining (B19)–(B23) gives the explicit Taylor-stage estimate

\[
\begin{aligned}
Q_{B\times B}(F)\le{}&
3\sum_{\rm same}\Delta^2
-4\sum_{\rm adj}w\Delta^2
-(4-8h^2)\sum_{\rm opp}w\\
&+\left(\frac{20}{3}h+\frac83h^2\right)n^2\sigma^2
+4n^2\alpha b.
\end{aligned}
\tag{B24}
\]

## 4. Degree and cluster-size estimates

Define T_j=sum_{u in B_j}t_u and S_j=sum_{u in B_j}t_u^2. Then

\[
\sum_jT_j=0,\qquad \sum_jS_j=n\sigma^2.
\tag{B25}
\]

Expanding the unweighted sums gives

\[
\begin{aligned}
\sum_{\rm same}\Delta^2
&=\sum_j(2|B_j|S_j-2T_j^2)\\
&\le\left(\frac12+2\rho\right)n^2\sigma^2-2\sum_jT_j^2,\\
\sum_{\rm adj}\Delta^2
&=\sum_j\bigl((|B_{j-1}|+|B_{j+1}|)S_j-2T_jT_{j+1}\bigr)\\
&\ge\left(\frac12-2\rho\right)n^2\sigma^2-2\sum_jT_jT_{j+1}.
\end{aligned}
\tag{B26}
\]

The four-cycle identity, including its sign, is

\[
\sum_jT_jT_{j+1}
=(T_0+T_2)(T_1+T_3)=-(T_0+T_2)^2\le0.
\tag{B27}
\]

Therefore

\[
3\sum_{\rm same}\Delta^2-4\sum_{\rm adj}\Delta^2
\le\left(-\frac12+14\rho\right)n^2\sigma^2.
\tag{B28}
\]

To account for missing adjacent edges, put

\[
M=\sum_{\rm adj}(1-w_{uv})\Delta_{uv}^2.
\]

By Delta_uv^2<=2(t_u^2+t_v^2), with each adjacent pair counted only once,

\[
M\le2\sum_j\sum_{u\in B_j}t_u^2
   \sum_{v\in B_{j-1}\cup B_{j+1}}(1-w_{uv}).
\tag{B29}
\]

The loop-inclusive degree assumption (B0) gives

\[
\sum_{v\in V}(1-w_{uv})\le\left(\frac14+\eta\right)n.
\]

Subtracting the missing neighbors in the opposite cluster, and discarding other nonnegative missing-edge counts, yields

\[
\begin{aligned}
\sum_{v\in B_{j-1}\cup B_{j+1}}(1-w_{uv})
&\le \left(\frac14+\eta\right)n
       -|B_{j+2}|+\sum_{v\in B_{j+2}}w_{uv}\\
&\le (\eta+\rho)n+\sum_{v\in B_{j+2}}w_{uv}.
\end{aligned}
\tag{B30}
\]

In particular, no extra 1/n term is introduced: w_uu=1 is essential to the stated complement row bound. Combining (B29)–(B30) and |t_u|<=h+alpha gives

\[
M\le2(\eta+\rho)n^2\sigma^2
      +2(h+\alpha)^2\sum_{\rm opp}w.
\tag{B31}
\]

The last opposite sum has both orientations, exactly as in (B8): the preceding expression sums over every u and its opposite-cluster neighbors.

Since sum_adj w Delta^2=sum_adj Delta^2-M, (B28) and (B31) imply

\[
\begin{aligned}
&3\sum_{\rm same}\Delta^2-4\sum_{\rm adj}w\Delta^2
 -(4-8h^2)\sum_{\rm opp}w\\
&\qquad\le\left(-\frac12+22\rho+8\eta\right)n^2\sigma^2
 -\left(4-8h^2-8(h+\alpha)^2\right)\sum_{\rm opp}w.
\end{aligned}
\tag{B32}
\]

Because alpha<=h/2 and h<=1/32, the parenthesized coefficient satisfies

\[
4-8h^2-8(h+\alpha)^2
\ge4-26h^2
\ge4-\frac{26}{1024}
=\frac{2035}{512}>0.
\tag{B33}
\]

Thus this opposite-edge contribution is nonpositive and may safely be discarded.

## 5. Final rational constants

Equations (B24), (B32), and (B33) now give

\[
Q_{B\times B}(F)
\le\left[-\frac12+22\rho+8\eta
           +\frac{20}{3}h+\frac83h^2\right]n^2\sigma^2
    +4n^2\alpha b.
\tag{B34}
\]

The h-error is increasing for h>=0. At the chosen endpoint it is exactly

\[
\frac{20}{3}\frac1{32}+\frac83\frac1{32^2}
=\frac5{24}+\frac1{384}=\frac{27}{128}.
\tag{B35}
\]

Hence the stronger bound

\[
Q_{B\times B}(F)
\le\left(-\frac{37}{128}+22\rho+8\eta\right)n^2\sigma^2
    +4n^2\alpha b
\tag{B36}
\]

holds. Since all error parameters are nonnegative, -37/128<=-1/4, 8eta<=22eta, and 4alpha b<=22alpha b. This proves (B6), with the explicit constants (B7).

## Assembly interface and review points

- Input: equilibrium, loop-inclusive density at least 3/4-eta, the stated four-cluster bounds, and alpha<=h/2.
- Output: (B6) with **b=|X|/n**, valid uniformly for all n and 0<h<=1/32.
- The proof uses no local-minimum assumption beyond equilibrium. The separate full-test-function assembly must supply Hessian nonnegativity and exceptional-vertex estimates.
- Review the adjacent-pair factor two in (B19), the sign of R in (B17), and the subtraction of opposite missing neighbors in (B30).
- The source's changing absolute constants have all been replaced; the final constants are rational and do not depend on n.
- Fresh verification approved this auxiliary proof. This is not by itself a complete M2 proof.

AI assistance: the assigned bulk-prover agent derived and wrote the explicit constant bookkeeping. Will has not yet reviewed these steps.
