import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-! Finite identities used in the bulk argument. All pair sums are ordered. -/
namespace Kuramoto
open scoped BigOperators

theorem cross_square_difference {V : Type*} (s r : Finset V) (t : V → ℝ) :
    (∑ u ∈ s, ∑ v ∈ r, (t u - t v)^2) =
    (r.card : ℝ) * (∑ u ∈ s, t u ^ 2) +
    (s.card : ℝ) * (∑ v ∈ r, t v ^ 2) -
    2 * (∑ u ∈ s, t u) * (∑ v ∈ r, t v) := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  ring

theorem centered_square_difference {V : Type*} (s : Finset V) (t : V → ℝ)
    (ht : ∑ u ∈ s, t u = 0) :
    (∑ u ∈ s, ∑ v ∈ s, (t u-t v)^2) =
    2*(s.card : ℝ)*(∑ u ∈ s, t u^2) := by
  rw [cross_square_difference, ht]
  ring

theorem four_cycle_product (a b c d : ℝ) (h : a+b+c+d = 0) :
    a*b+b*c+c*d+d*a = -(a+c)^2 := by
  have hd : d = -(a+b+c) := by linarith
  rw [hd]
  ring

theorem four_cycle_product_nonpos (a b c d : ℝ) (h : a+b+c+d = 0) :
    a*b+b*c+c*d+d*a ≤ 0 := by
  rw [four_cycle_product a b c d h]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem adjacent_test_square (a b : ℝ) :
    (1+b)^2+(a-1)^2 = 2-2*(a-b)+a^2+b^2 := by ring

theorem opposite_test_square (a b : ℝ) :
    (1-(-1))^2+(a-(-b))^2 = 4+(a+b)^2 := by ring

/-- Symmetrizing an odd pair interaction explains the exact factor one half.
This identity is valid for arbitrary real symmetric weights. -/
theorem weighted_sine_symmetrization {V : Type*} (s : Finset V)
    (w : V → V → ℝ) (t : V → ℝ)
    (hw : ∀ u ∈ s, ∀ v ∈ s, w u v = w v u) :
    2 * (∑ u ∈ s, ∑ v ∈ s, t u * w u v * Real.sin (t u-t v)) =
      ∑ u ∈ s, ∑ v ∈ s, w u v * (t u-t v) * Real.sin (t u-t v) := by
  have hswap : (∑ u ∈ s, ∑ v ∈ s, t v * w u v * Real.sin (t u-t v)) =
      -(∑ u ∈ s, ∑ v ∈ s, t u * w u v * Real.sin (t u-t v)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [hw v hv u hu, show t v-t u = -(t u-t v) by ring, Real.sin_neg]
    ring
  have hexpand : (∑ u ∈ s, ∑ v ∈ s, w u v * (t u-t v) * Real.sin (t u-t v)) =
      (∑ u ∈ s, ∑ v ∈ s, t u * w u v * Real.sin (t u-t v)) -
      (∑ u ∈ s, ∑ v ∈ s, t v * w u v * Real.sin (t u-t v)) := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [hexpand, hswap]
  ring

/-- The finite four-cluster moment estimate, before inserting graph edges. -/
theorem four_moment_coercivity (m S T : Fin 4 → ℝ) (n ρ : ℝ)
    (hS : ∀ j, 0 ≤ S j)
    (hlo : ∀ j, (1/4-ρ)*n ≤ m j) (hhi : ∀ j, m j ≤ (1/4+ρ)*n)
    (hT : ∑ j, T j = 0) :
    3*(∑ j, (2*m j*S j-2*(T j)^2)) -
      4*((m 1+m 3)*S 0+(m 0+m 2)*S 1+(m 1+m 3)*S 2+(m 2+m 0)*S 3 -
        2*(T 0*T 1+T 1*T 2+T 2*T 3+T 3*T 0)) ≤
      (-1/2+14*ρ)*n*(∑ j, S j) := by
  have hsame (j : Fin 4) : m j*S j ≤ (1/4+ρ)*n*S j :=
    mul_le_mul_of_nonneg_right (hhi j) (hS j)
  have hadj (j k l : Fin 4) : (1/2-2*ρ)*n*S j ≤ (m k+m l)*S j := by
    have hh : (1/2-2*ρ)*n ≤ m k+m l := by linarith [hlo k,hlo l]
    exact mul_le_mul_of_nonneg_right hh (hS j)
  have hTsum : T 0+T 1+T 2+T 3 = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hT
  have hcycle := four_cycle_product_nonpos (T 0) (T 1) (T 2) (T 3) hTsum
  change 3*((2*m 0*S 0-2*(T 0)^2)+((2*m 1*S 1-2*(T 1)^2)+
    ((2*m 2*S 2-2*(T 2)^2)+((2*m 3*S 3-2*(T 3)^2)+0)))) -
    4*((m 1+m 3)*S 0+(m 0+m 2)*S 1+(m 1+m 3)*S 2+(m 2+m 0)*S 3 -
      2*(T 0*T 1+T 1*T 2+T 2*T 3+T 3*T 0)) ≤
      (-1/2+14*ρ)*n*(S 0+(S 1+(S 2+(S 3+0))))
  nlinarith only [hsame 0,hsame 1,hsame 2,hsame 3,
    hadj 0 1 3,hadj 1 0 2,hadj 2 1 3,hadj 3 2 0,hcycle,
    sq_nonneg (T 0),sq_nonneg (T 1),sq_nonneg (T 2),sq_nonneg (T 3)]

end Kuramoto
