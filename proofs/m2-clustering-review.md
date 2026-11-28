# Independent review of B/C: finite-size four-cluster extraction

Date: 2026-11-26. Reviewed `m2-clustering.md`, Draft 1, using the approved auxiliary A and the stated finite simple graph Kuramoto setting. **Verdict: APPROVE B and C as stated.** No mathematical defect, hidden limiting argument, or finite-size exception was found. These auxiliary results do not by themselves establish global synchronization or M2.

The relevant [source Lemma 1, Lemma 4, Definition 1 and Theorem 2](https://arxiv.org/html/2608.20010v1) were checked for conventions and intended conclusions. No search code, numerical candidate, or other prover notes were used. This is independent mathematical review, not human review or formal proof-assistant verification.

## Structural pass

The energy convention has the same equilibrium and Hessian as the original target. B only needs the source complement inequality, which follows from the local-minimum Hessian condition. Every complement edge in the draft is unordered, whereas the source inequality sums ordered pairs: the division by two is correct. Loops have zero complement contribution and are excluded from the graph H.

The normalization nu=(delta+1)/n implies the exact complement degree bound n-1-deg_G(v)<=n(1-nu); no missing minus-one or asymptotic correction occurs. All sets ultimately used are actual vertex subsets obtained from neighborhoods. The phase estimates are on the circle, so no incompatible choices of angular representatives enter the construction.

The final wrapper uses the source bulk definition with fixed arcs of radius h and measures offsets from their centers. Its required properties are the four mass bounds, the centered mean absolute offset and mean offset bounds, and the exceptional-vertex bound. C verifies each property with the prescribed parameters, without requiring h,rho,alpha,beta to coincide or beta to be the actual exceptional fraction.

## Detailed B audit

### Complement count and defect

From complement degrees,

    m <= (1/8+gamma/2)n^2.

Dividing the ordered complement inequality by two gives

    sum_complement C <= (-1/4+a^2/2-b^2/4)n^2.

Because C>=-2, comparison with -2m yields

    m >= (1/8-a^2/4+b^2/8)n^2
      >= (1/8-gamma^2/4)n^2.

Adding 2m to the upper inequality and using the upper m bound gives

    0 <= S <= (gamma+a^2/2-b^2/4)n^2
             <= (gamma+gamma^2/2)n^2 <= 2gamma n^2.

Thus all factors of two in the edge-count step are correct.

For d=d_T(t,pi), cos(t)=-cos(d), so the exact factorization is

    C(t)+2 = (1-cos d)(2+cos d).

Since 2+cos d>=1 and 1-cos d=2sin^2(d/2)>=2d^2/pi^2>=d^2/8, an edge discarded at antipodal error greater than w contributes more than w^2/8 to S. The number discarded is at most 16gamma n^2/w^2. Doubling retained edge counts therefore gives

    2|E(H)| >= (1/4-gamma^2/2-32gamma/w^2)n^2.

The stated D is correct. Its simplification D<=33gamma/w^2 follows from gamma*w^2<=2, which is vastly weaker than the stated parameter range. Also maxdeg(H)<=(1/4+gamma)n exactly.

### Good vertices and first pair

Let U=(1/4+gamma)n. The sum of the nonnegative deficits U-deg_H(v) is at most (gamma+D)n^2. Every nongood vertex has deficit greater than (gamma+r)n. Hence its number is bounded above by

    (gamma+D)/(gamma+r) * n
      <= 34gamma/(r*w^2) * n.

Here w^2=epsilon^2/2^12, r=epsilon^2/2^10, and gamma=epsilon^6/2^40, so this last coefficient is exactly

    34epsilon^2/2^18 <= 34/2^26 < 1/1024.

In particular a good vertex exists for every positive finite n compatible with the assumptions. Since r<=1/2^18<1/8, its degree is at least (1/4-r)n>n/8, larger than the number of nongood vertices. It has a good neighbor, with no divisibility or large-n assumption.

For a good H-edge uv, circular triangle inequalities give

    N_H(v) within 2w of theta_u,
    N_H(u) within w of theta_u+pi.

These neighborhoods have the stated lower and upper sizes. Their containing arcs are disjoint because 3w<pi. Consequently their union T and complement R satisfy both displayed size estimates, including |R|>n/4.

### Second pair

Every x in T has cos(2(theta_x-theta_*))>=1-8w^2: the larger phase error is 2w, and cos z>=1-z^2/2. The real part of the rotated second order parameter is at most gamma, giving exactly

    sum_R (1+cos(2(theta_x-theta_*)))
      <= n-2|T|+gamma*n+8w^2|T|
      <= (4r+gamma+8w^2)n.

For distance d to the two quarter-turn centers, 1+cos(2y)=2sin^2(d)>=d^2/2. Thus vertices farther than epsilon/2 contribute more than epsilon^2/8 each. Their number is at most

    [8(4r+gamma+8w^2)/epsilon^2]n
      = [3/64+8gamma/epsilon^2]n.

The equality is exact: 4r=epsilon^2/256 and 8w^2=epsilon^2/512. Moreover

    8gamma/epsilon^2 = epsilon^4/2^37 <= 2^-53,
    3/64+2^-53 < 1/16.

Therefore more than

    (1/4-1/16-1/1024)n = (191/1024)n > 0

vertices remain in R after excluding both angularly unsuitable and nongood vertices. This proves existence of u' at every finite n. Its good neighbor v' exists by the same global degree argument as before. The two new neighborhood arcs have radii at most

    epsilon/2+2w = 17epsilon/32 < epsilon,
    epsilon/2+w  = 33epsilon/64 < epsilon

about opposite quarter-turn centers. Relabeling them according to those centers is legitimate even when u' is near 3pi/2.

All four final containing arcs have radius at most epsilon, with center separation at least pi/2. Since 2epsilon<=1/8<pi/2, they are pairwise disjoint, which also makes the vertex sets pairwise disjoint. Their sizes are at least (1/4-r)n>=(1/4-epsilon)n. This proves B in full.

## Detailed C audit

With epsilon equal to the prescribed positive minimum, epsilon<=1/16 and

    gamma<=2^-64,
    eta_cl=gamma^2/16=epsilon^12/2^84<=2^-132.

Thus eta_cl<=gamma and eta_cl<=1/64. In fact f_A(gamma)=gamma^2/16 exactly in this range. Applying A with e=eta_cl and t=gamma yields both order parameters strictly below gamma, including at the non-strict connectivity endpoint. The connectivity assumption also implies nu>=3/4-gamma, so all B hypotheses hold.

The h-arcs defining B_j are disjoint because 2h<=1/2<pi/2. Since epsilon<=h/2, S_j lies in B_j; the other S_k cannot intersect B_j, because h+epsilon<=3/8<pi/2. Consequently

    (1/4-epsilon)n <= |B_j| <= (1/4+3epsilon)n.

The parameter choice epsilon<=rho/4 makes these stronger than the required rho bounds. Summing the four lower bounds gives |B|>=(1-4epsilon)n>=3n/4>0 and |E|<=4epsilon*n<=beta*n/2<=beta*n.

At most 4epsilon*n bulk vertices lie outside the four S_j. On the S_j the absolute offset is at most epsilon; on the remaining bulk it is at most h. Hence

    average_B |x_v| <= epsilon+4epsilon*h/(1-4epsilon)
                    <= epsilon+(4/3)epsilon
                    = (7/3)epsilon
                    <= (7/24)alpha < alpha/2.

The second inequality uses precisely h<=1/4 and 1-4epsilon>=3/4. The bulk mean has absolute value bounded by this average. Subtracting that mean increases the mean absolute offset by at most its absolute value, yielding average_B |t_v|<alpha. This verifies all source clustering requirements, with room at every endpoint.

## Scope and issues

No correction is required. The proof supplies genuine explicit constants, and every existential selection follows from a strictly positive cardinality bound. For small n the hypotheses may be impossible; no separate large-n exception is silently assumed.

The displayed beta remains only an upper bound for |E|/n. The draft correctly warns that later claims forcing the exceptional set to vanish must use its actual fraction when needed. Such later energy estimates, normalization conversions, and the final theorem are outside this approval.
