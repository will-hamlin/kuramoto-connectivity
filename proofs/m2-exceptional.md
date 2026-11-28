# Explicit exceptional-vertex estimates (M2, draft 1)

Prepared 2026-11-26. This analytic proof of the exceptional-vertex step passed fresh-agent review; see `m2-exceptional-review.md`. It is not by itself a completed upper-bound theorem and has not received human review. No numerical minimization or unquantified compactness is used.

The starting argument is [Lepsveridze–Zhang, arXiv:2608.20010v1, Section 5, Lemmas 8–10](https://arxiv.org/html/2608.20010v1#S5). The clustering convention is their Definition 1. The constants below replace the existence-only constants in those lemmas. All trigonometric arguments are in radians.

## Constants and interface

For every real h with 0<h<=1/4, take

\[
q_0=\frac{23}{32},\qquad
\kappa(h)=\frac{h^2}{320000},\qquad
K=4,\qquad C_2=16,\qquad
\tau_0(h)=\frac{h^2}{30720000}=\frac{\kappa(h)}{96}.
\]

**G: ideal exceptional vertex.** Suppose phi has circular distance at least h/2 from each quarter turn, 0<=W_j<=1/4, and

\[
\sum_{j=0}^3W_j\geq q_0,
\qquad
\sum_{j=0}^3W_j\sin(j\pi/2-\phi)=0.
\]

Then some complex z with |z|=1 satisfies

\[
\sum_{j=0}^3W_j\cos(j\pi/2-\phi)|z-i^j|^2
\leq-\kappa(h).
\tag{G}
\]

**H: perturbed exceptional vertex.** Suppose an equilibrium (G,theta) is (h,rho,alpha,beta)-clustered in the definition below, its normalized degree satisfies (delta+1)/n>=3/4-eta, and

\[
0\leq\eta,\rho,\alpha,\beta\leq\tau_0(h).
\]

For every exceptional vertex u there is a complex z_u of modulus one for which

\[
\sum_{j=0}^3\sum_{v\in B_j}
w_{uv}\cos(\theta_v-\theta_u)
|z_u-i^j(1+it_v)|^2
\leq-\frac{\kappa(h)n}{2}.
\tag{H}
\]

Local minimality is not required for either G or H beyond the equilibrium assumption in H. Later application to a local minimum supplies equilibrium automatically.

## G1: elementary trigonometric bound

Quarter-turn rotation and cyclic relabeling reduce to

\[
\phi\in[h/2,\pi/2-h/2].
\]

Write s=sin(phi), c=cos(phi), S=s+c, and

\[
\Xi=\sqrt{1+s^2}+\sqrt{1+c^2}.
\]

Both s and c are positive. With p=sc>=0, direct squaring gives

\[
\Xi^2=3+2\sqrt{2+p^2},\qquad S^2=1+2p.
\]

The elementary bound sqrt(2+p^2)<=sqrt(2)+p implies

\[
\Xi^2\leq 3+2\sqrt2+2p
\leq(3+2\sqrt2)(1+2p).
\]

Consequently Xi<=(1+sqrt(2))S, and hence

\[
\frac{\Xi}{\Xi+S}\leq\frac1{\sqrt2}.
\tag{G1}
\]

The non-strict inequality is sufficient because q_0 has an explicit gap above 1/sqrt(2). Indeed,

\[
(567/800)^2=321489/640000>1/2,
\qquad 23/32-567/800=1/100,
\]

so q_0-1/sqrt(2)>1/100.

## G2: quantitative replacement for compactness

Put

\[
a=W_0+W_2,\quad b=W_1+W_3,\quad Q=a+b,\quad
H=ac+ibs,\quad R=|H|.
\]

Equilibrium says that W_0-W_2+i(W_1-W_3)=r(c+is) for a real r. Since a,b>=Q-1/2>=7/32, we have R>=7/32>0. Choose z=H/R. Expanding squared distances yields the exact identity

\[
\sum_j W_j\cos(j\pi/2-\phi)|z-i^j|^2=2(r-R).
\tag{G2}
\]

If r<=0, then 2(R-r)>=7/16, which is larger than kappa(h) throughout 0<h<=1/4. We therefore assume r>0 below.

Nonnegativity of the weights and their upper bounds imply

\[
a\geq rc,\qquad b\geq rs,\qquad
a\leq\tfrac12-rc,\qquad b\leq\tfrac12-rs.
\tag{G3}
\]

In particular Q<=1-rS. If R<=r, the relation R^2=a^2c^2+b^2s^2 and the lower bounds in G3 give

\[
a\leq r\sqrt{1+s^2},\qquad
b\leq r\sqrt{1+c^2}.
\]

It follows that Q<=r Xi and Q<=1-rS. Eliminating r gives Q<=Xi/(Xi+S)<=1/sqrt(2), contradicting Q>=q_0. Thus

\[
e:=R^2-r^2>0.
\]

**Key quantitative step.** Retaining e in the same calculation gives

\[
a^2c^2=R^2-b^2s^2
\leq r^2(1-s^4)+e
=r^2c^2(1+s^2)+e.
\]

Since sqrt(A+B)<=sqrt(A)+sqrt(B) for A,B>=0,

\[
a\leq r\sqrt{1+s^2}+\frac{\sqrt e}{c},\qquad
b\leq r\sqrt{1+c^2}+\frac{\sqrt e}{s}.
\]

Let L=1/s+1/c. Summing and using r<=(1-Q)/S yields

\[
Q\leq r\Xi+L\sqrt e
\leq\frac{1-Q}{S}\Xi+L\sqrt e,
\]

and therefore

\[
Q\leq\frac{\Xi}{\Xi+S}
 +\frac{S}{\Xi+S}L\sqrt e
\leq\frac1{\sqrt2}+L\sqrt e.
\tag{G4}
\]

Both s,c are at least m=sin(h/2), so L<=2/m. The explicit q_0 gap gives

\[
e\geq\frac{m^2}{40000}.
\tag{G5}
\]

Also a,b<=1/2 imply R<=1/2. Each of W_0-W_2 and W_1-W_3 has modulus at most 1/4, so r<=sqrt(2)/4<1/2. Thus R+r<=1 and

\[
2(R-r)=\frac{2e}{R+r}\geq2e\geq\frac{m^2}{20000}.
\]

For 0<=x<=1, integration of cos(t)>=1-t^2/2 gives sin(x)>=x-x^3/6>=x/2. Applying this with x=h/2 gives m>=h/4. Consequently

\[
2(R-r)\geq\frac{h^2}{320000}=\kappa(h).
\]

Together with G2 this proves G, including the required endpoints phi=h/2 and phi=pi/2-h/2. Rotating z back handles every quarter-turn sector.

## H1: clustered configuration and approximate weights

Here the graph is finite, simple and undirected. Add w_uu=1 for analysis; loops change neither equilibrium nor energy. Let B_j consist of vertices within circular distance h of j*pi/2, B be their disjoint union, and E its complement. For v in B_j write theta_v=j*pi/2+x_v with x_v in [-h,h], and define

\[
\bar t=|B|^{-1}\sum_{v\in B}x_v,\qquad t_v=x_v-\bar t.
\]

The clustering assumptions used here are exactly

\[
(1/4-\rho)n\leq |B_j|\leq(1/4+\rho)n,
\quad |\bar t|\leq\alpha,
\quad\sum_{v\in B}|t_v|\leq\alpha|B|,
\quad |E|\leq\beta n.
\]

For u in E, set phi=theta_u-bar(t) and W_j=n^{-1}sum_{v in B_j}w_uv. The degree and cluster-size assumptions give

\[
0\leq W_j\leq1/4+\rho,
\qquad \sum_jW_j\geq3/4-\eta-\beta.
\tag{H1}
\]

The last inequality uses the loop-inclusive degree lower bound and subtracts at most |E| contributions. For v in B_j, theta_v-theta_u=j*pi/2-phi+t_v. Sine is 1-Lipschitz. The equilibrium equation at u and the bound on edges from u to E therefore show

\[
|D_\phi(W)|\leq\alpha+\beta,
\qquad
D_\phi(X)=\sum_jX_j\sin(j\pi/2-\phi).
\tag{H2}
\]

## H2: exact weight repair with explicit cost

Set lambda=(1+4rho)^{-1} and W'_j=lambda W_j. Then 0<=W'_j<=1/4 and

\[
\|W-W'\|_1=(1-\lambda)\sum_jW_j\leq4\rho,
\qquad |D_\phi(W')|\leq\alpha+\beta.
\]

For arbitrary phi write s=sin(phi), c=cos(phi), d=W'_2-W'_0, and f=W'_1-W'_3. Then D_phi(W')=sd+cf. If |s|>=|c|, change the pair (W'_0,W'_2) to have difference -cf/s; this target lies in [-1/4,1/4] because |c/s|<=1 and |f|<=1/4. If |c|>|s|, change (W'_1,W'_3) symmetrically to make its difference -sd/c.

To justify the precise cost: for any pair (a,b) in [0,1/4]^2, its difference b-a can be increased to any target in [b-a,1/4] by first increasing b up to 1/4 and then decreasing a. It can similarly be decreased to any target in [-1/4,b-a]. The total coordinate movement equals the change of difference. Thus either repair has l1 cost at most sqrt(2)|D_phi(W')|, because the chosen denominator has modulus at least 1/sqrt(2).

The resulting weights satisfy

\[
0\leq\widetilde W_j\leq1/4,
\quad D_\phi(\widetilde W)=0,
\quad
\|W-\widetilde W\|_1
\leq4\rho+\sqrt2(\alpha+\beta)
\leq4(\rho+\alpha+\beta).
\tag{H3}
\]

This proves the requested K=4 while preserving the sharper repair estimate.

If all four error parameters are at most tau, then H1 and H3 imply

\[
\sum_j\widetilde W_j
\geq\frac34-(6+2\sqrt2)\tau
\geq\frac34-9\tau.
\tag{H4}
\]

The exact arithmetic bound 6+2sqrt(2)<9 follows from 2<9/4. Hence tau<=1/288 ensures the repaired total is at least 23/32.

## H3: phase and test-value perturbations

Assume alpha<=h/2. Because u lies outside all closed bulk arcs, phi=theta_u-bar(t) is at least h/2 from all quarter turns. Also |t_v|<=h+alpha<=3h/2<=3/8<1. We can therefore apply G to the repaired weights and obtain |z_u|=1 with ideal contribution at most -kappa(h).

For any unit complex z and a=i^j, put A=z-a and b=-iat. Then |A|<=2 and |b|=|t|. For |t|<=1,

\[
\big||A+b|^2-|A|^2\big|
\leq2|A||b|+|b|^2\leq5|t|.
\]

Using this bound together with |cos(d+t)-cos(d)|<=|t| and |A|^2<=4 gives

\[
\left|\cos(d+t)|z-a(1+it)|^2
 -\cos(d)|z-a|^2\right|\leq9|t|.
\tag{H5}
\]

After summing H5 over neighbors in B and dividing by n, this error is at most 9alpha. Replacing the ideal weights W by the balanced weights W-tilde costs at most 4||W-W-tilde||_1, since |cos(d)||z-i^j|^2<=4. Thus the normalized actual contribution is at most

\[
-\kappa(h)+16\rho+(9+4\sqrt2)\alpha+4\sqrt2\beta
\leq-\kappa(h)+16(\rho+\alpha+\beta).
\tag{H6}
\]

The coefficient bounds use sqrt(2)<=3/2. This supplies the explicit perturbation constant C_2=16.

## H4: choosing tau_0 and closing the estimate

For 0<h<=1/4, the proposed tau_0=h^2/30720000 satisfies

\[
\tau_0\leq h/2,\qquad \tau_0\leq1/288,
\qquad 48\tau_0=\kappa(h)/2.
\]

The first inequality follows from 2h<=30720000; the second from h^2<=1/16 and 30720000*16>288. These elementary comparisons ensure the phase-domain, repaired-mass, and |t_v| restrictions used above. Finally H6 gives normalized contribution at most -kappa(h)/2, proving H after multiplying by n.

## Claim boundary and remaining verification

The proof establishes G and H with explicit constants for every 0<h<=1/4. It does not choose the bulk constant h_0, prove quantitative clustering, or supply the final eta. Those are separate dependencies. No source lemma is used with changed phase domain, weight cap, equilibrium condition, or total-mass hypothesis. The only normalization used in H is (delta+1)/n; transferring the completed theorem to the mission's delta/(n-1) convention remains a separate final-statement check.

Original quantitative steps are G4–G5 and H3–H6. They replace the source's compactness step and unnamed perturbation constants. A fresh verifier should check these steps first, then the quadrant rotation, loop-inclusive degree count, and exact repair cost.

AI disclosure: an AI proof agent read the cited section and derived this explicit quantitative draft. Will is not represented as having independently reviewed or approved its mathematics.
