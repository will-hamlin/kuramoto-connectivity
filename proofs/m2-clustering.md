# B and C: explicit finite-size four-cluster extraction

Draft 1, 2026-11-26. Independent review approved B/C; see `m2-clustering-review.md`. This quantifies Lepsveridze–Zhang [arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1), Lemma 4 and Theorem 2. All complement edges below are unordered; diagonal loops are excluded from the complement. Internal connectivity is nu=(delta+1)/n.

## B. Four arcs with prescribed radius and mass

Let 0<epsilon<=1/16, and set

    gamma = epsilon^6 / 2^40,
    w = epsilon/64,
    r = epsilon^2/1024.

Suppose a local minimum on a finite simple graph satisfies nu>=3/4-gamma and |rho_1|,|rho_2|<=gamma. Then there are a phase theta_* and four disjoint sets S_j, j=0,1,2,3, such that

    |S_j| >= (1/4-epsilon)n,
    d_T(theta_v,theta_*+j*pi/2) <= epsilon  for v in S_j.

### Complement defect and pruning

Write a=|rho_1|, b=|rho_2|, m=|E(complement G)| and C(t)=cos(t)-cos(t)^2. The degree bound gives

    m <= (1/8+gamma/2)n^2.

Source Lemma 1, divided by two, gives

    sum_complement C <= (-1/4+a^2/2-b^2/4)n^2.

As C>=-2, these imply

    m >= (1/8-gamma^2/4)n^2,
    0 <= S := sum_complement(C+2) <= (gamma+gamma^2/2)n^2 <= 2gamma n^2.

For d=d_T(t,pi) in [0,pi],

    C(t)+2=(1-cos d)(2+cos d) >= 1-cos d >= 2d^2/pi^2 >= d^2/8.

Here sin y>=2y/pi on [0,pi/2] follows from concavity, and pi<4. Form H by retaining exactly the complement edges with antipodal phase error at most w. Every removed edge has C+2>w^2/8. Thus at most 16gamma n^2/w^2 edges are removed. Consequently

    maxdeg(H) <= (1/4+gamma)n,
    2|E(H)| >= (1/4-D)n^2,
    D := gamma^2/2+32gamma/w^2 <= 33gamma/w^2.

### High-degree vertices and the first opposite pair

Call a vertex good if deg_H(v)>=(1/4-r)n. Comparing the total degree to the upper bound shows that the number of nongood vertices is at most

    ((gamma+D)/(gamma+r))n <= (34gamma/(r*w^2))n
      = (34epsilon^2/2^18)n < n/1024.

For justification, each nongood vertex has deficit more than (gamma+r)n from the common upper bound (1/4+gamma)n, whereas the sum of all deficits is at most (gamma+D)n^2. All terms are nonnegative.

A good vertex exists. Each good vertex has more than n/8 neighbors, so has a good neighbor. Choose such an edge uv and set theta_*=theta_u,

    S_0=N_H(v),  S_2=N_H(u).

Both sizes are at least (1/4-r)n and at most (1/4+gamma)n. Every phase in S_0 lies within 2w of theta_*; every phase in S_2 lies within w of theta_*+pi. The sets are disjoint, since the two centers are pi apart and 3w<pi.

### The second opposite pair

Put T=S_0 union S_2 and R=V\T. Then

    |T| >= (1/2-2r)n,
    |R| >= (1/2-2gamma)n > n/4.

On T, cos(2(theta_x-theta_*))>=1-8w^2. Using |rho_2|<=gamma gives the exact finite-size bound

    sum_{x in R} [1+cos(2(theta_x-theta_*))]
       <= n-2|T|+gamma*n+8w^2|T|
       <= (4r+gamma+8w^2)n.

For an angle y, let d be its circular distance to the set {pi/2,3pi/2}, so 0<=d<=pi/2. Then 1+cos(2y)=2sin^2(d)>=d^2/2. Therefore fewer than or at most

    [8(4r+gamma+8w^2)/epsilon^2]n
       = [3/64+8gamma/epsilon^2]n < n/16

vertices of R can be farther than epsilon/2 from both quarter-turn centers. Since |R|>n/4, fewer than n/16 are excluded by this test, and fewer than n/1024 vertices in all V are nongood, there exists a good u' in R within epsilon/2 of a quarter-turn center. It has a good neighbor v' in H.

The sets N_H(v') and N_H(u') have size at least (1/4-r)n, and lie respectively within epsilon/2+2w and epsilon/2+w of opposite quarter-turn centers. Name these S_1 and S_3 according to their centers (interchanging the names if u' lies near 3pi/2). All four sets lie in arcs of radius at most epsilon; since 2epsilon<pi/2 the arcs are pairwise disjoint. Finally r<=epsilon, giving the required size lower bound. All existence arguments used strict positive cardinality bounds; no sufficiently-large-n assumption or limit is used.

## C. Explicit clustering wrapper

Fix 0<h<=1/4 and positive rho,alpha,beta. Define

    epsilon = min(1/16, h/2, rho/4, beta/8, alpha/8),
    gamma = epsilon^6/2^40,
    eta_cl = gamma^2/16 = epsilon^12/2^84.

Every nonsynchronized local minimum with nu>=3/4-eta_cl is (h,rho,alpha,beta)-clustered in the source's Definition 1 after a global rotation.

Indeed eta_cl<=gamma and eta_cl<=1/64. Verified lemma A, applied with t=gamma, gives both order parameters strictly below gamma. Apply B. Rotate theta_* to zero and let B_j consist of all vertices with phase within h of j*pi/2. These sets are disjoint. Since epsilon<=h/2 and h<=1/4, S_j is contained in B_j and other S_k do not intersect B_j. Therefore

    (1/4-epsilon)n <= |B_j| <= (1/4+3epsilon)n,
    |E| <= 4epsilon*n <= beta*n.

Write x_v for the phase offset in B_j. At most 4epsilon*n bulk vertices are outside the S_j. Since |B|>=(1-4epsilon)n,

    average_B |x_v| <= epsilon + 4epsilon*h/(1-4epsilon)
       <= (7/3)epsilon <= (7/24)alpha < alpha/2.

Thus the mean offset bar(t) has magnitude at most alpha/2, and t_v=x_v-bar(t) satisfies average_B|t_v|<=alpha. This proves all source clustering requirements. In particular the allowed upper bound beta need not equal the actual exceptional fraction; later energy estimates must use b=|E|/n when extracting its vanishing.

## Provenance and scope

The source supplies the complement-defect and successive opposite-pair strategy. This draft supplies explicit pruning, degree, angle and parameter constants, and checks the finite-size inequalities. It uses source Lemma 1 and independently checked auxiliary A. It is not by itself an explicit synchronization theorem. AI assistance is disclosed; independent and human review status must remain separate.
