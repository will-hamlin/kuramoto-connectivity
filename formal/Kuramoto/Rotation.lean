import Kuramoto.MomentIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem energy_sub_const (G : SimpleGraph V) (θ : V → ℝ) (c : ℝ) :
    energy G (fun u => θ u - c) = energy G θ := by
  simpa only [sub_eq_add_neg] using energy_add_const G θ (-c)

theorem synchronized_sub_const_iff (θ : V → ℝ) (c : ℝ) :
    Synchronized (fun u => θ u - c) ↔ Synchronized θ := by
  simp only [Synchronized, sub_sub_sub_cancel_right]

theorem localMin_sub_const {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (c : ℝ) :
    IsLocalMin (energy G) (fun u => θ u - c) := by
  have hbase : IsLocalMin (energy G) (fun u => (θ u - c) + c) := by
    simpa only [sub_add_cancel] using h
  have hc : Continuous (fun ψ : V → ℝ => fun u => ψ u + c) := by
    apply continuous_pi
    intro u
    exact (continuous_apply u).add continuous_const
  have hh := hbase.comp_continuous hc.continuousAt
  simpa only [Function.comp_def, energy_add_const] using hh

theorem cosine_sum_sub_const (θ : V → ℝ) (c : ℝ) :
    (∑ u, Real.cos (θ u - c)) = (∑ u, Real.cos (θ u)) * Real.cos c +
      (∑ u, Real.sin (θ u)) * Real.sin c := by
  simp only [Real.cos_sub, Finset.sum_add_distrib, Finset.sum_mul]

theorem sine_sum_sub_const (θ : V → ℝ) (c : ℝ) :
    (∑ u, Real.sin (θ u - c)) = (∑ u, Real.sin (θ u)) * Real.cos c -
      (∑ u, Real.cos (θ u)) * Real.sin c := by
  simp only [Real.sin_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Circular moment magnitudes are invariant under a common phase rotation. -/
theorem momentSquare_sub_const (θ : V → ℝ) (c k : ℝ) :
    momentSquare (fun u => θ u - c) k = momentSquare θ k := by
  unfold momentSquare
  rw [← sum_cos_difference (fun u => k * (θ u - c)),
    ← sum_cos_difference (fun u => k * θ u)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  ring

/-- A common rotation makes the first circular moment real and nonnegative.
The zero-moment case is included, without any nonzero hypothesis. -/
theorem exists_first_moment_gauge (θ : V → ℝ) :
    ∃ c : ℝ, (∑ u, Real.sin (θ u - c)) = 0 ∧
      0 ≤ (∑ u, Real.cos (θ u - c)) ∧
      (∑ u, Real.cos (θ u - c)) ^ 2 = momentSquare θ 1 := by
  let z : ℂ := ⟨∑ u, Real.cos (θ u), ∑ u, Real.sin (θ u)⟩
  have hc : ‖z‖ * Real.cos z.arg = ∑ u, Real.cos (θ u) := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin z.arg = ∑ u, Real.sin (θ u) := Complex.norm_mul_sin_arg z
  have hreal : (∑ u, Real.cos (θ u - z.arg)) = ‖z‖ := by
    rw [cosine_sum_sub_const, ← hc, ← hs]
    calc
      _ = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by ring
      _ = ‖z‖ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨z.arg, ?_, ?_, ?_⟩
  · rw [sine_sum_sub_const, ← hc, ← hs]
    ring
  · rw [hreal]
    exact norm_nonneg _
  · rw [hreal, Complex.sq_norm, Complex.normSq_apply]
    simp only [z, momentSquare, one_mul, pow_two]

end Kuramoto
