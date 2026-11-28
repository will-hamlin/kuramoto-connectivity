import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real-lift formulation of the finite, simple, unweighted Kuramoto problem.
`ExplicitSynchronizationBound` is a target proposition, not a proved theorem.
No definition replaces local minimality by the weaker Hessian condition.
-/

open scoped BigOperators

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- The actual graph energy: each unordered edge occurs twice in the sum. -/
noncomputable def energy (G : SimpleGraph V) (θ : V → ℝ) : ℝ := by
  classical
  exact -(1 / 2 : ℝ) * ∑ u, ∑ v, if G.Adj u v then Real.cos (θ u - θ v) else 0

/-- Equality of phases modulo a full turn, rather than equality of real lifts. -/
def Synchronized (θ : V → ℝ) : Prop :=
  ∀ u v, Real.cos (θ u - θ v) = 1

theorem synchronized_iff_integer_turns (θ : V → ℝ) :
    Synchronized θ ↔ ∀ u v, ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = θ u - θ v := by
  simp only [Synchronized, Real.cos_eq_one_iff]

theorem energy_add_const (G : SimpleGraph V) (θ : V → ℝ) (c : ℝ) :
    energy G (fun u => θ u + c) = energy G θ := by
  classical
  simp [energy]

/-- The mission's normalization, with `n-1` taken in the reals. -/
noncomputable def connectivity (G : SimpleGraph V) : ℝ := by
  classical
  exact (G.minDegree : ℝ) / ((Fintype.card V : ℝ) - 1)

/-- Exact requested theorem, represented only as a proposition while work is incomplete. -/
def ExplicitSynchronizationBound : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
    (3 / 4 : ℝ) - 1 / 2 ^ 601 ≤ connectivity G →
    ∀ θ : Fin n → ℝ, IsLocalMin (energy G) θ → Synchronized θ

/-- A straight perturbation of real phase lifts. -/
def perturb (θ q : V → ℝ) (t : ℝ) : V → ℝ := fun u => θ u + t * q u

@[simp] theorem perturb_zero (θ q : V → ℝ) : perturb θ q 0 = θ := by
  funext u
  simp [perturb]

theorem continuous_perturb (θ q : V → ℝ) : Continuous (perturb θ q) := by
  apply continuous_pi
  intro u
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- Local minimality restricts to every real straight line. -/
theorem isLocalMin_along_perturb {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (q : V → ℝ) :
    IsLocalMin (fun t => energy G (perturb θ q t)) 0 := by
  have h' : IsLocalMin (energy G) (perturb θ q 0) := by simpa using h
  exact h'.comp_continuous (continuous_perturb θ q).continuousAt

/-- Ordered quadratic form of the Hessian; it is twice the directional Hessian. -/
noncomputable def quadraticForm (G : SimpleGraph V) (θ q : V → ℝ) : ℝ := by
  classical
  exact ∑ u, ∑ v, if G.Adj u v then
    Real.cos (θ u - θ v) * (q u - q v) ^ 2 else 0

/-- The first derivative along a line, with the ordered-sum normalization. -/
noncomputable def firstVariation (G : SimpleGraph V) (θ q : V → ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ u, ∑ v, if G.Adj u v then
    Real.sin (θ u - θ v) * (q u - q v) else 0

end Kuramoto
