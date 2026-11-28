# M2 fallback plan — prepared 2026-11-26

Historical plan, completed after Will removed dollar/CPU-minute gates. All auxiliary steps below have explicit proof files and separate approved reviews. The assembly in `m2-theorem.md` establishes eta=2^-601 and passed full independent mathematical review plus a separate statement audit. This plan is not the proof artifact; its former resource gates are superseded by `../notes/stage-2-authorization.md`.

Primary source: [Lepsveridze–Zhang, arXiv:2608.20010v1](https://arxiv.org/html/2608.20010v1). Its complete text was read in Stage 0. The source review is `notes/upper-bound-review.md`; the normalization check is `notes/statement-audit.md`.

## Target and conventions

Produce an exact rational eta>0 such that, for every finite simple graph with n>=2,

    delta(G) >= (3/4-eta)(n-1)

implies that all local minima of the Kuramoto energy are synchronized. Degenerate minima must be covered. No claim about almost-everywhere convergence is included.

In the proof use the distinct internal quantity nu=(delta+1)/n. The source's intermediate hypotheses concern nu. Retain the final exact inequality delta<=max_j(|B_j|-1), so nu<=max_j|B_j|/n. Since nu>=delta/(n-1), the resulting internal theorem implies the target for every finite size. Do not discard the minus one or appeal only to asymptotics.

## Dependency graph and scope boundaries

```text
Source L1 + P1 + L2 + inequality (9)
                |
                v
A: effective order-parameter bound (replacement for L3)
                |
Source L1 ------+----> B: effective four-cluster extraction (replacement for L4)
                            |
                            v
                    C: effective clustering wrapper (T2)

Source L5 --> D: explicit bulk Taylor bounds (L6)
                    |
                    v
             E: explicit combinatorial bulk bound (L7)
                    |
                    v
             F: explicit bulk corollary (C1)

Source L8 --> G: uniform exceptional-vertex gap (replacement for L9 compactness)
                    |
                    v
             H: explicit perturbation allowances (L10)

F + H ------> I: explicit combined negativity (P2)
C + I + source L11 ---> J: final all-size contradiction and statement audit
```

Each node has a local mathematical deliverable. In particular B concerns phase clustering, G concerns five real variables on a compact domain, and I combines displayed inequalities. None may assume the desired graph synchronization conclusion.

Citable existing statements: source Lemmas 1, 2, 5, 8, 11; Proposition 1; inequality (9). Their hypotheses and energy/edge-count factors must be checked when used. A self-contained final paper may reproduce their short arguments, but that is not necessary for a citation-based proof.

Quantitative reworking required: Lemmas 3, 4, 6, 7, 9, 10; Theorem 2; Corollary 1; Proposition 2; final parameter selection. Merely citing their existential constants would not complete M2.

## First proof task: A, a two-variable algebraic estimate

Let a=|rho_1|, b=|rho_2|, and e be the degree deficit from 3/4. The source provides

    0 <= a <= 1/4+e,       0 <= b <= 1,
    1-2a^2+b^2 <= sqrt(16(1/4+e)^2 - 8a^2(1-b)).

Deliverable: an explicit rational 0<e0<1/4 and an explicit effective function f_A(epsilon)>0 such that e<=min(e0,f_A(epsilon)) forces a,b<=epsilon. Require a rational formula or finite exact procedure; an unevaluated compactness minimum is not acceptable. In the graph application, check that nu>1/2 implies connectedness before citing the half-circle argument leading to inequality (9).

Prover checklist:

1. Establish nonnegativity of the left side before squaring, uniformly for e<=e0.
2. Expand the polynomial inequality exactly, retaining the degree-error term 8e+16e^2.
3. Use a rational quadratic majorant for the mixed term in a,b, with a strictly negative coefficient for each of a^2 and b^2.
4. Solve the resulting inequalities explicitly for e as a function of epsilon.
5. Fresh verifier checks the expansion and all signs, including epsilon outside the small-parameter range if the lemma states that range.

This is the first bounded proof attempt because its inputs and conclusion are low-dimensional and independently checkable. Do not start B until A's constants pass a fresh verification.

## B and C: quantify clustering without limiting sequences

For B, introduce separate rational tolerances for phase radius, missing-edge rejection, degree deficit, and the fraction of excluded vertices. Do not reuse a single epsilon for quantities with different units.

Required accounting objects:

    C(t)=cos(t)-cos(t)^2,
    m=number of complement edges,
    S=sum_{uv in complement}(C(theta_u-theta_v)+2).

Obtain explicit upper/lower bounds for m/n^2 and an upper bound for S/n^2 from the cited order-parameter inequalities. Retain all a,b,e dependence. Then specify an angular cutoff w and a certified positive lower bound for C(t)+2 when the distance from t to pi is at least w. This turns the S bound into an explicit count of discarded complement edges.

Prove quantitative degree concentration in the retained complement graph. List explicit inequalities ensuring: a good vertex exists; it has a good neighbor; their two neighborhoods are disjoint; enough remaining vertices lie near the other two quarter-turn centers; another good adjacent pair exists there. Track angular errors under each triangle inequality. All counting arguments must work for finite n without an unstated n>=N assumption.

Output B: a concrete function f_B(epsilon)>0 that gives the conclusion of source Lemma 4 when both the degree deficit and the two order parameters are below f_B(epsilon). It is acceptable to overestimate severely; every dependence must be explicit.

For C choose an auxiliary epsilon satisfying, with strict separation where required,

    epsilon<h,
    3epsilon<=rho,
    4epsilon<=beta,
    epsilon + 4epsilon*h/(1-4epsilon) <= alpha/2,
    4epsilon<1.

The output of B supplies gamma; A must give |rho_1|,|rho_2|<=gamma/2. Define the resulting degree allowance from the minimum of these explicitly produced quantities. This is a parameter substitution, not a new compactness argument.

## D, E, F: bulk estimate with named constants

Retain source formulas (14)–(22) exactly, including the distinction that adjacent-cluster sums count undirected edges once while same/opposite sums count twice. Replace every changing C by a separately named rational constant.

Required deliverables:

- An explicit interval for h and the stated restriction alpha<=h/2.
- Uniform Taylor bounds for each of the five terms in equation (17), with signed remainder control.
- Exact coefficient accounting for same-cluster, adjacent-cluster, and opposite-cluster sums.
- A numerical h0 and positive rational c,C yielding

      Q_bulk <= (-c+C(rho+e))*n^2*sigma^2 + C*n^2*alpha*beta.

The opposite-edge coefficient must be checked before discarding that term. Select h<h0 strictly. Source Corollary 1 cannot be used with its unspecified h0,c,C when extracting eta.

## G and H: a certified exceptional-vertex margin

Choose a rational q0 with 1/sqrt(2)<q0<3/4; q0=23/32 is a proposed input, not a final eta. After h is fixed, quantify the gap on

    phi in [h/2, pi/2-h/2],
    W_j in [0,1/4],
    sum W_j >= q0,
    sum W_j*sin(pi*j/2-phi)=0.

The explicit target is a positive rational lower bound kappa for

    2*(|H|-r),
    H=(W_0+W_2)*cos(phi) + i*(W_1+W_3)*sin(phi),
    r=sum W_j*cos(pi*j/2-phi).

Possible bounded tasks: derive a conservative analytic inequality from the source contradiction, or validate the entire feasible compact domain with outward-rounded interval subdivision and explicit exclusion rules. Evaluating sampled points is insufficient. A certified finite subdivision is permissible; an unevaluated global minimization is not.

For H preserve the weight-repair cost from the source:

    sum |W_j-Wtilde_j| <= 4rho+sqrt(2)*(alpha+beta).

Supply rational K,C2 so the repaired total weight remains at least q0, and the energy error is at most C2*(rho+alpha+beta). Audit the scalar cosine and squared-distance Lipschitz estimates separately. Explicitly require alpha<=h/2 and h+alpha<1. These are needed by the perturbation argument.

## I and J: conditional parameter schedule

Only after D–H are verified, instantiate the following schedule with their actual rational constants:

1. Fix h strictly inside the verified bulk range; fix q0; obtain kappa>0.
2. Choose tau0 small enough to satisfy all H constraints, including

       (2+3K)*tau0 <= 3/4-q0,
       3C2*tau0 <= kappa/2,
       tau0<=h/2,       h+tau0<1.

3. Choose tau<=tau0 so that

       2C*tau <= c/2,
       (C+4)*tau <= kappa/2,
       tau<1/4.

4. Choose positive rational rho=alpha=beta<=tau/2. Apply the explicit C procedure to obtain eta_cl.
5. Choose the final positive rational eta below eta_cl and tau, and enforce 3/4-eta>1/4+rho with strict slack.

Check the combined inequality

    Q_total <= (-c+C(rho+eta))*n^2*sigma^2
               + n^2*beta*(C*alpha-kappa+4beta).

The parameter beta in this last step must be the actual exceptional fraction |E|/n (or the argument must explicitly replace the initially allowed upper bound). Negativity forces both exceptional vertices and bulk variance to vanish. Then cite Lemma 11 and use the exact finite-n normalization argument at the start of this plan.

## Verification gates and artifacts

- Separate prover files A through J, with input/output constants and no undefined large/small constants.
- A machine-readable constants ledger: exact rational values, dependency names, every required inequality, and outward-rounded trigonometric enclosures where used.
- Fresh structural review before detailed line checking; reject a dependency that simply assumes clustering or negativity at the final density without quantifying it.
- Independent re-derivation of A and G; these replace the main compactness steps.
- Final statement audit covers all n>=2, all local minima including degeneracy, and the fixed unweighted-graph convention.
- Will reviews the final key steps before paper claims or submission. AI assistance and unverified portions remain explicit.

The user subsequently directed continued work without dollar or CPU-minute gates. A, B/C, bulk D/E/F and exceptional G/H are now proved and independently reviewed in separate files. Continue through assembly and full verification, with no allocation request. This dependency plan itself establishes no theorem.
