# Kuramoto connectivity: an explicit gap below 3/4

A quantitative synchronization theorem for finite graphs, with an eight-page paper and a complete Lean 4 formalization.

Maintained by [Will Hamlin](https://github.com/will-hamlin). Research, proof development, formalization, and separate AI reviews were AI-assisted. Human mathematical review remains pending.

[Read the paper](output/pdf/explicit-kuramoto-bound.pdf) · [Lean theorem](formal/Kuramoto/Final.lean) · [Verification](docs/verification.md) · [Detailed proof](proofs/m2-theorem.md) · [Build status](https://github.com/will-hamlin/kuramoto-connectivity/actions/workflows/lean.yml)

## Result

| Result | Paper | Lean verification | Human review |
| :--- | :---: | :---: | :---: |
| Explicit Kuramoto upper bound: **μ_c ≤ 3/4 − 2⁻⁶⁰¹** | [PDF](output/pdf/explicit-kuramoto-bound.pdf) | ✅ [Complete](formal/Kuramoto/Final.lean) | Pending |

The qualitative improvement below 3/4 and the proof strategy are due to [Lepsveridze–Zhang](https://arxiv.org/abs/2608.20010). This project supplies a conservative explicit constant and a complete formal proof. The exact value of the critical connectivity is not determined here.

### Precise statement

Let G be any finite simple undirected unweighted graph on n ≥ 2 vertices, with minimum degree δ. Define

$$\mu(G)=\frac{\delta}{n-1}, \qquad E_G(\theta)=-\sum_{\{u,v\}\in E(G)}\cos(\theta_u-\theta_v).$$

If

$$\mu(G)\ge\frac34-2^{-601},$$

then **every local minimum of E_G on the phase torus (ℝ/2πℤ)ⁿ is fully synchronized**. This includes non-strict and degenerate minima. Taking the infimum of sufficient thresholds gives the displayed bound on μ_c.

The theorem concerns the energy landscape. It makes no claim about almost-everywhere convergence of trajectories, an improved lower bound, or a direct robotics/biology application.

## Verification

- **47 proof modules**, all imported by the final theorem, passed a clean local build.
- **514 theorem declarations**, including generated helpers, passed the transitive axiom audit.
- The dependency union is exactly `propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry` holes or custom axioms in the result.
- Separate AI auditors inspected the compiled statement and the kernel/dependency evidence. A synthetic-axiom negative control was correctly rejected.
- Lean **4.19.0** and mathlib **v4.19.0** are pinned. The GitHub workflow rebuilds the project and reruns the axiom and statement checks on Linux.

The checkmark denotes Lean verification. It does not denote human approval or journal peer review. See the [verification report and trust boundary](docs/verification.md).

## Reproduce

Install [Lean through elan](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/will-hamlin/kuramoto-connectivity.git
cd kuramoto-connectivity
python3 scripts/verify_sources.py
cd formal
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean StatementCheck.lean
```

`Audit.lean` fails on an empty theorem selection or any axiom outside the three-name allowlist. The default library imports `Kuramoto.Final`, so the build checks the complete theorem rather than a partial collection of lemmas.

Windows users can also run `scripts/check_formal.ps1 -Lake <path-to-lake.exe>` from the repository root. See [formal/README.md](formal/README.md) for the toolchain and theorem names.

## Repository guide

| Path | Contents |
| :--- | :--- |
| [output/pdf/](output/pdf/) | The paper, ready to read or download |
| [paper/](paper/) | Editable LaTeX and manuscript validation |
| [formal/](formal/) | Lean sources, pinned dependencies, statement inspection, and audit evidence |
| [proofs/](proofs/) | Expanded analytic proof and separate AI review reports |
| [certify/](certify/) | Exact rational constants ledger; separate from the Lean proof |
| [notes/formal-verification.md](notes/formal-verification.md) | Proof map and differences between the analytic and formal presentations |
| [notes/human-review.md](notes/human-review.md) | Statement and key steps for human review |

## Attribution and status

Credit for the qualitative upper-bound theorem and its strategy belongs to Lepsveridze–Zhang. The paper also cites Kassabov–Strogatz–Townsend, O'Keeffe, Canale, Yoneda–Tatsukawa–Teramae, and Taylor. No priority claim for the original qualitative theorem is made.

AI assistants performed literature screening, quantitative proof development, constant selection, formalization, compiler-driven revisions, manuscript preparation, and separate verification passes. Those passes used fresh agents but are not claimed to be cross-model-family review. Will is the responsible human maintainer; human mathematical review remains outstanding.

This is a public research draft, not a peer-reviewed publication. The [pre-publication literature refresh](notes/publication-check.md) records the scope and limits of the novelty check.

The presentation takes inspiration from [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures); this repository is an independent project.
