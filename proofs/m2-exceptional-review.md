# Independent review of the explicit exceptional-vertex estimates

Reviewed 2026-11-26. Target: `proofs/m2-exceptional.md`, draft 1. This review was performed independently of the proof author, with no access to other local proofs or search/prover reasoning. The only external source inspected was [Lepsveridze–Zhang, arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1#S5), specifically Definition 1 and the exceptional-vertex argument in Section 5. The proof file was not edited.

**Verdict: PASS for auxiliary claims G and H as stated.** No substantive mathematical error or unproved quantitative dependency was found. This verdict does not establish the final M2 theorem or an explicit final eta. The bulk estimate, quantitative clustering, and final assembly remain outside this review.

## Structural pass

The dependency order is valid: G1 supplies a universal trigonometric estimate; G2 proves G with an explicit positive margin; H1 derives approximate weights from equilibrium; H2 repairs those weights while controlling mass; H3 controls the phase and test-value errors; H4 simultaneously satisfies all required restrictions. There is no circular use of H to prove G, and no local-minimum or Hessian assumption is silently used in either argument. The assumptions in the stated clustering definition agree with the source's Definition 1. The proof replaces the source's compactness step with an explicit inequality, and does not import the source's unnamed perturbation constants.

The values are uniform in the graph order, the vertex, and the admissible phase and weights:

\[
q_0=23/32,\quad \kappa(h)=h^2/320000,\quad K=4,
\quad C_2=16,\quad \tau_0(h)=\kappa(h)/96.
\]

All hold for every fixed real \(0<h\leq1/4\). A nonempty finite graph is understood wherever normalized degree is written.

## Detailed rederivation of G

1. **Sector reduction (lines 52–58).** Choose an integer k for which \(\phi'=\phi-k\pi/2\) lies in the first quadrant. The distance hypothesis gives \(h/2\leq\phi'\leq\pi/2-h/2\). Relabel \(W'_j=W_{j+k}\), with indices modulo four. If z' works after this relabeling, then \(z=i^kz'\) works originally: both the cosine arguments and the squared distances are preserved. No reflection, sign change, or omitted sector is needed.

2. **Trigonometric estimate (G1).** With \(p=sc\), direct multiplication gives \((1+s^2)(1+c^2)=2+p^2\), hence \(\Xi^2=3+2\sqrt{2+p^2}\). The inequality \(\sqrt{2+p^2}\leq\sqrt2+p\) follows by squaring nonnegative sides. Since \(S^2=1+2p\), the displayed bound \(\Xi\leq(1+\sqrt2)S\) follows. Dividing by \(\Xi+S>0\) gives the required ratio bound. The exact rational comparison with 567/800 proves \(q_0-1/\sqrt2>1/100\).

3. **Equilibrium and signed quadratic identity (G2).** Put \(V=(W_0-W_2)+i(W_1-W_3)\). Equilibrium is \(\operatorname{Im}(e^{-i\phi}V)=0\), so \(V=re^{i\phi}\) for a real r. Consequently
   \[
   \sum_jW_j\cos(j\pi/2-\phi)=r,
   \qquad \sum_jW_j\cos(j\pi/2-\phi)i^j=ac+ibs=H.
   \]
   Expanding \(|z-i^j|^2=2-2\operatorname{Re}(\overline z i^j)\) proves the identity \(2r-2\operatorname{Re}(\overline zH)\). Taking \(z=H/R\) therefore gives exactly \(2(r-R)\), with the claimed sign. Since \(a,b\geq Q-1/2\geq7/32\), \(R^2\geq(7/32)^2(c^2+s^2)\); division by R is safe. For r nonpositive, \(2(R-r)\geq7/16>\kappa(h)\).

4. **Weight inequalities and strict positivity of e (G3).** When r is positive, \(W_0=(a+rc)/2\) and \(W_2=(a-rc)/2\) give \(rc\leq a\leq1/2-rc\). The corresponding inequalities hold for b and rs. Thus \(Q\leq1-rS\). If \(R\leq r\), then \(a^2c^2\leq r^2-r^2s^4=r^2c^2(1+s^2)\), and the symmetric inequality holds for b. Since s and c are positive, division and summation are valid. Combining \(Q\leq r\Xi\) and \(r\leq(1-Q)/S\) contradicts the explicit mass gap. Therefore \(e=R^2-r^2>0\).

5. **Quantitative margin (G4–G5).** Keeping e in the same calculation gives
   \[
   a\leq r\sqrt{1+s^2}+\sqrt e/c,\qquad
   b\leq r\sqrt{1+c^2}+\sqrt e/s.
   \]
   Eliminating r yields the displayed G4. With \(m=\sin(h/2)>0\), one has \(L\leq2/m\), so \(1/100<L\sqrt e\leq2\sqrt e/m\). This actually gives \(e>m^2/40000\), and the weaker non-strict displayed bound is valid. The caps give \(R\leq1/2\) and \(r\leq\sqrt2/4<1/2\), so \(2(R-r)=2e/(R+r)\geq2e\). Finally \(\sin(h/2)\geq h/4\) yields \(2(R-r)\geq h^2/320000\). Endpoints of the admissible sector cause no division by zero. This explicitly proves uniformity without compactness.

## Detailed rederivation of H

1. **Degree and equilibrium errors (H1–H2).** With analytical loops, \(\sum_vw_{uv}=\deg(u)+1\). For an exceptional vertex u, subtracting all contributions indexed by E, including its loop, removes at most \(|E|\). Thus the bulk mass is at least \(3/4-\eta-\beta\) exactly, for every finite n. The upper cap follows from the cluster size. Replacing the bulk sine arguments by their ideal values costs at most \(n^{-1}\sum_{v\in B}|t_v|\leq\alpha\); the exceptional sine terms cost at most beta. The loop sine is zero, so there is no extra loop error.

2. **Scaling and exact repair (H3).** Since the bulk sets are disjoint, \(\sum_jW_j\leq1\). Therefore scaling by \(\lambda=(1+4\rho)^{-1}\) costs at most \(4\rho\), achieves the cap 1/4, and does not enlarge the balance defect. Choosing the larger of \(|s|,|c|\) guarantees denominator at least \(1/\sqrt2\). The target difference is within \([-1/4,1/4]\). For a capped pair, an increase in its difference is achieved monotonically by increasing its second coordinate, then decreasing its first as necessary, stopping at the target; a decrease uses the reverse operations. Each moved coordinate contributes to the difference with the same sign. Hence the total movement equals the absolute difference change, exactly as claimed. This proves the sharper cost \(4\rho+\sqrt2(\alpha+\beta)\), and therefore K=4.

3. **Repaired mass (H4).** Subtracting this cost from H1 gives
   \[
   \sum_j\widetilde W_j\geq3/4-\eta-4\rho-\sqrt2\alpha-(1+\sqrt2)\beta.
   \]
   Under the common bound tau, the loss is \((6+2\sqrt2)\tau<9\tau\). Since \(3/4-23/32=1/32\), tau at most 1/288 suffices.

4. **Phase domain and perturbation (H5–H6).** The triangle inequality for circular distance gives distance from each quarter turn strictly greater than \(h-|\bar t|\geq h/2\). Also \(|t_v|\leq h+\alpha\leq3h/2<1\). For the product estimate, use the decomposition
   \[
   \cos(d+t)(|A+b|^2-|A|^2)
   +(\cos(d+t)-\cos d)|A|^2.
   \]
   The two absolute values are bounded by \(5|t|\) and \(4|t|\), respectively. This justifies 9, without requiring a bound of 4 on the perturbed squared distance. Summation gives 9alpha. The weight replacement costs at most four times its L1 cost even when the cosines are negative. Consequently the three error coefficients are exactly \(16\), \(9+4\sqrt2\), and \(4\sqrt2\), all at most 16. Thus C2=16 is valid.

5. **Final parameter check.** For the entire allowed h interval, \(\tau_0=h^2/30720000\) is at most h/2 and 1/288. It also satisfies \(48\tau_0=\kappa/2\). Inserting the three bounded errors into H6 therefore gives normalized contribution at most \(-\kappa/2\), which is precisely H after multiplication by n.

## Flaw list and integration boundaries

- **Substantive mathematical flaws:** none found.
- **Blocking exposition omissions:** none found. The scaling argument uses the immediate fact \(\sum_jW_j\leq1\); writing it explicitly would be optional clarification.
- **Source compatibility:** the phase domain, weight cap, equilibrium balance, clustering convention, and ideal mass hypothesis agree with the cited exceptional-vertex framework. The new constants are independently established here.
- **Finite-size normalization:** no asymptotic degree replacement occurs. For later integration, if \(n\geq2\) and \(d=\delta/(n-1)\), then \((\delta+1)/n=d+(1-d)/n\geq d\). Thus the mission's degree threshold implies the loop-normalized threshold with the same eta. A one-vertex graph is synchronous and needs separate mention because d is undefined there.
- **Degenerate local minima:** G/H require only equilibrium, so they do not exclude or overlook degenerate minima. Their later use in a full proof still requires the other estimates and the final obstruction argument.
- **Final M2 claim:** no positive final eta has been verified by this review. In particular, the explicit tau0 here is an exceptional-vertex tolerance, not by itself the final synchronization gap.

No numerical minimization, sampling-based proof, limiting argument, or unquantified compactness was used in this verification. This is an AI mathematical review, not a representation of independent human approval.
