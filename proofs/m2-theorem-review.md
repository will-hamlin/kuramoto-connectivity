# Independent review of the explicit M2 theorem

**Verdict: PASS.** Reviewed on 2026-11-26. No mathematical flaw or missing hypothesis was found in the supplied assembly and its four analytic dependencies. This is an independent AI mathematical review, not a formal proof certificate or a human endorsement.

## Exact scope of the verdict

The reviewed argument proves the following statement: for every finite simple undirected unweighted graph on n >= 2 vertices, if its minimum degree satisfies delta/(n-1) >= 3/4 - 2^(-601), then every local minimum of E(theta) = -sum_edges cos(theta_u-theta_v) is fully synchronized. The quantification includes degenerate local minima. It does not assert that every second-order critical point synchronizes, and it does not assert almost-everywhere convergence of the gradient flow. The corresponding upper bound for the mission's local-minimum critical connectivity follows.

I read the assembly and all four supplied proofs, checked their mathematics and interfaces independently, and consulted the primary [Lepsveridze–Zhang paper, arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1) for the cited input estimates and normalization. I did not open earlier reviewer verdicts, prover conversations, search data, or numerical graph-search results. The short status statements embedded in the proof files were not treated as evidence.

The source inputs checked were Proposition 1, Lemmas 1 and 2, and the local-field argument underlying equation (9). Their assumptions agree with the application here. The source's connectivity is (delta+1)/n, and its energy differs from the mission energy by an additive constant. No strict-Hessian or nondegeneracy assumption is needed for these inputs.

## 1. Order parameters

The algebraic squaring is legitimate because a <= 17/64 makes 1-2a^2+b^2 strictly positive. Direct expansion gives the displayed polynomial. Applying 8b <= 2+8b^2 gives the coefficient 12a^2-2; since 12(17/64)^2 = 867/1024 < 1, this coefficient is at most -1. Dropping the remaining negative fourth powers therefore gives 2a^2+b^2 <= 8e+16e^2 <= (33/4)e. The strict conclusion a,b < t follows from the deliberately weaker bound a,b <= 3 sqrt(e) <= 3t/4.

The graph argument supplies all the algebraic hypotheses. Connectivity follows from nu > 1/2 by considering a smallest component. A local minimum gives equilibrium and PSD; a diagonal Hessian test, followed by the bookkeeping loop, gives r_u >= 1/n. If the first order parameter exceeds 1-nu, its positive real value and the local-field distance bound put every phase strictly in the same open semicircle. The half-circle lemma applies to the connected graph. Thus a <= 1-nu. Proposition 1 can be applied with the smaller parameter 3/4-e, which lies in [0,1].

## 2. Quantitative clustering

The complement bounds are correctly in unordered-edge units. Dividing source Lemma 1 by two gives the displayed defect upper bound. Combining C >= -2 with a <= gamma gives m >= (1/8-gamma^2/4)n^2, while the loop-inclusive degree bound gives m <= (1/8+gamma/2)n^2. Hence the total nonnegative defect is at most 2 gamma n^2.

The identity C(pi+d)+2 = (1-cos d)(2+cos d), together with the elementary sine bound, gives the stated d^2/8 estimate on the full circular-distance domain. The removed-edge and retained-degree estimates have the correct factors of two. For bad vertices, comparing individual deficits with the common maximum degree yields at most 34 gamma/(r w^2) times n bad vertices. With the chosen functions this is 34 epsilon^2/2^18 times n, strictly below n/1024 throughout epsilon <= 1/16.

The first good edge exists: a good vertex has more than n/8 neighbors, while fewer than n/1024 vertices are bad. Its two neighborhoods lie in disjoint opposite arcs and have the required masses. The second-order-parameter estimate on the remaining vertices has the correct term n-2|T|. Using 1+cos(2y) >= d^2/2 gives an excluded fraction at most 3/64+8 gamma/epsilon^2, strictly below 1/16. Since |R| > n/4, a second good vertex with the required quarter-turn position exists. Its good neighbor yields the other opposite pair. The four arcs are pairwise disjoint. All existence statements use positive cardinality inequalities valid for finite n, without a limiting argument or a lower bound on n.

The wrapper defines each B_j as the full closed h-arc, which is important for the exceptional lemma. It gives the two-sided cluster mass bound, the exceptional mass bound, and both offset bounds. In particular average_B |x_v| <= (7/3)epsilon < alpha/2, so |bar(t)| < alpha/2 and average_B |t_v| < alpha. The source definition and the explicit bulk/exceptional hypotheses are therefore simultaneously satisfied. Taking eta_cl = gamma^2/16 supplies both the order-parameter and density hypotheses of the clustering argument.

## 3. Bulk quadratic form

I checked the ordered versus unordered conventions in (B8)–(B9). Adjacent pairs are counted once before the explicit factor two in the quadratic-form expansion; same and opposite pairs are ordered. The identity t_u-t_v = x_u-x_v gives |Delta| <= 2h independently of the centering offset.

The equilibrium calculation (B17) has the correct signs and one-half factors. Its exceptional remainder is bounded by n^2 alpha b using the actual b=|X|/n. In (B19), the adjacent squared distance is 2-2Delta+t_u^2+t_v^2 and the cosine is sin Delta, including the wraparound pair B_3,B_0. The subsequent error bounds follow from the explicitly proved global trigonometric inequalities. The discarded opposite terms have the required nonpositive sign.

The cluster expansion and sum_j T_j=0 give sum_j T_j T_(j+1)=-(T_0+T_2)^2, so the -1/2 leading coefficient in (B28) is correct. Missing adjacent neighbors are bounded by total missing neighbors minus missing opposite neighbors. The loop convention makes that total exactly at most (1/4+eta)n; no 1/n error is lost. Consequently (B31) and the coefficients 22rho+8eta in (B32) are correct. The remaining opposite-edge coefficient is positive under h <= 1/32 and alpha <= h/2.

The endpoint trigonometric error is 27/128, leaving -37/128 before weakening to -1/4. This proves the claimed c=1/4,C=22 bound, with its necessary factor alpha b. Only equilibrium is used here.

## 4. Exceptional vertices

For the ideal vertex, quarter-turn relabeling preserves the expression and reduces phi to the stated sector. The formula for Xi^2 and the bound Xi <= (1+sqrt(2))(s+c) are correct. The rational comparison 567/800 > 1/sqrt(2) gives the explicit gap greater than 1/100.

Equilibrium makes the first-harmonic vector r(c+is), with r real. The choice z=(ac+ibs)/R is valid because a,b >= 7/32 imply R >= 7/32. Expanding the energy gives exactly 2(r-R). The case r <= 0 is immediately negative. For r > 0, the four weight constraints imply both a >= rc,b >= rs and a <= 1/2-rc,b <= 1/2-rs. These yield the contradiction if R <= r and the quantitative lower bound on e=R^2-r^2 otherwise. The divisions by s and c are valid in the closed reduced sector. Since s,c >= sin(h/2), the mass gap implies e >= sin(h/2)^2/40000. The bounds R+r <= 1 and sin(h/2) >= h/4 give kappa=h^2/320000 as claimed.

For a real exceptional vertex, subtracting at most |X| loop-inclusive incidences supplies the required bulk mass. Approximate balance costs at most alpha+b. Scaling the weights costs at most 4rho because their unscaled sum is at most 1. Repairing one opposite pair is feasible within [0,1/4]^2, with exact L1 cost equal to the change in its difference; choosing the larger sine/cosine denominator gives the claimed sqrt(2) factor. Thus the repaired mass is at least 3/4-9tau.

Because the bulk sets are full closed arcs, an exceptional phase is more than h from each original center. Shifting by bar(t), of magnitude at most alpha <= h/2, puts it in the ideal lemma's permitted domain. The estimate (H5) correctly separates the test-value error from the cosine error and totals at most 9|t|. The resulting constants in (H6) are bounded by 16 for each of rho,alpha,b. The choice tau_0=kappa/96 ensures the total error is at most kappa/2. The exceptional conclusion is uniform and does not require PSD.

## 5. Assembly and degenerate minima

The finite-size conversion is exact:

    (delta+1)/n - delta/(n-1) = (n-1-delta)/(n(n-1)) >= 0.

The hypotheses therefore pass to nu without a loss. Replacing the permitted exceptional upper bound beta_0 by the actual fraction b preserves all clustering assumptions used by the exceptional lemma. The bulk lemma uses this same actual b from its definition, so the two estimates match.

Complex Hessian tests are legitimate by adding the real and imaginary quadratic forms. The independently chosen unit values on X give 2Q_XB <= -kappa b n^2; their mutual block is at most 4b^2n^2. The resulting coefficients are bounded away from zero by the ledger comparisons, proving sigma=0 and b=0 exactly. This reasoning would not work with a fixed beta_0 substituted for b in the bulk error; the supplied proof correctly avoids that substitution.

In the exact quarter-turn configuration, the Hessian test eliminates every opposite edge individually because all its surviving terms are nonpositive. Equilibrium equates the two adjacent degrees at each vertex, and summing over each cluster makes all four unordered adjacent-edge counts equal to m. Rotating B_0 by t and B_1 by -t changes the energy by exactly m[2sin(t)-sin(2t)]. For m>0 this is negative for arbitrarily small negative t. This rules out the remaining degenerate second-order critical configuration using actual local minimality, without conflating PSD with local minimality. If m=0, every edge is internal to a cluster and nu <= max_j |B_j|/n <= 1/4+rho, contradicting the density hypothesis.

## 6. Exact constants and reproducibility

The parameter substitutions give epsilon=2^(-43), gamma=2^(-298), eta_cl=2^(-600), and eta=2^(-601). The resulting kappa=1/1310720000 and tau_0=1/125829120000 agree with their definitions. All lemma domains, required upper bounds, and final strict negativity margins hold.

I reran `wsl .venv-wsl/bin/python certify/m2_constants.py`. It exited successfully with 36 rational checks, the symbolic polynomial identity, and eta=2^-601. The default Windows Python lacked SymPy; using the existing WSL environment resolved that execution issue. The regenerated JSON agrees with the claimed ledger. This computation verifies the arithmetic only; the analytic verification is given above.

The SHA-256 fingerprints of the versions initially reviewed are below. While this review was being written, the root agent updated status/provenance prose in the clustering, bulk, and exceptional files; the root reported that the mathematics was unchanged, and I inspected the changed status passages. These fingerprints deliberately identify the original review snapshots, not those later administrative revisions.

| File | SHA-256 |
| --- | --- |
| proofs/m2-theorem.md | 4DA40ED12375A00B60CF93BDBF34A796600867C552DB3F89A0EBF5876199CFEC |
| proofs/m2-order-parameters.md | 8E757B8D0037B3DF05B649C06556ADC367B7D0975CBDC8F87CECA06D61288EBF |
| proofs/m2-clustering.md | 375F49A9E0BBF7929DD0659FF511DE0094EEF5AAF56FAA4F9BD2510002D8181C |
| proofs/m2-bulk.md | 74FDEF290627EDE13D3ABC5F094A67DC13CEF66FD83AB55E8138B38A9BACAA51 |
| proofs/m2-exceptional.md | 8EE5216255E5EFC0DB3C93F5A0FF6C9C906BE6706B90EAEBACF7C180C053047B |
| certify/m2_constants.py | E928B1E15F7216516E1B93590B22E7814B47C470814570C6BA797E1010938D76 |
| certify/m2_constants.json | B5783370FE5C039629B640F0C34D3F4843DC9E35060E15B4196BE7A18F4E51A8 |

I did not edit any proof file. No correction is required for the stated theorem. The assembly's pending-review status prose can be updated separately to point to this verdict; this is an administrative matter, not a mathematical gap.
