import Kuramoto.BulkSums
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace Kuramoto

theorem pairSum_mono {V : Type*} (B : Finset V) {f g : V → V → ℝ}
    (h : ∀ u ∈ B, ∀ v ∈ B, f u v ≤ g u v) : pairSum B f ≤ pairSum B g :=
  Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => h u hu v hv

theorem sameSum_mono {V : Type*} (B : Finset V) (label : V → Fin 4) {f g : V → V → ℝ}
    (h : ∀ u ∈ B, ∀ v ∈ B, f u v ≤ g u v) : sameSum B label f ≤ sameSum B label g := by
  apply pairSum_mono
  intro u hu v hv
  split
  · exact h u hu v hv
  · exact le_rfl

theorem nextSum_mono {V : Type*} (B : Finset V) (label : V → Fin 4) {f g : V → V → ℝ}
    (h : ∀ u ∈ B, ∀ v ∈ B, f u v ≤ g u v) : nextSum B label f ≤ nextSum B label g := by
  apply pairSum_mono
  intro u hu v hv
  split
  · exact h u hu v hv
  · exact le_rfl

theorem oppSum_mono {V : Type*} (B : Finset V) (label : V → Fin 4) {f g : V → V → ℝ}
    (h : ∀ u ∈ B, ∀ v ∈ B, f u v ≤ g u v) : oppSum B label f ≤ oppSum B label g := by
  apply pairSum_mono
  intro u hu v hv
  split
  · exact h u hu v hv
  · exact le_rfl

theorem nextSum_le_pairSum {V : Type*} (B : Finset V) (label : V → Fin 4)
    {f : V → V → ℝ} (hf : ∀ u ∈ B, ∀ v ∈ B, 0 ≤ f u v) :
    nextSum B label f ≤ pairSum B f := by
  apply pairSum_mono
  intro u hu v hv
  split
  · exact le_rfl
  · exact hf u hu v hv

theorem bulk_same_cost_le {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * (a-b)^2 * Real.cos (a-b) ≤ (a-b)^2 := by
  calc
    _ ≤ w * (a-b)^2 * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _)
      (mul_nonneg hw0 (sq_nonneg _))
    _ ≤ (a-b)^2 := by nlinarith [mul_le_mul_of_nonneg_right hw1 (sq_nonneg (a-b))]

theorem bulk_adjacent_cost_le {w a b h : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hh : 0 ≤ h) (hh32 : h ≤ 1/32) (hd : |a-b| ≤ 2*h) :
    2*w*(2-2*(a-b)+a^2+b^2)*Real.sin (a-b) ≤
      4*w*(a-b)*Real.cos (a-b)-4*w*(a-b)^2 +
      ((8/3 : ℝ)*h+(8/3 : ℝ)*h^2)*(a-b)^2 + 4*h*(a^2+b^2) := by
  let r := a-b
  have hr : |r| ≤ 2*h := hd
  have hr2 : r^2 ≤ 4*h^2 := by
    nlinarith [sq_abs r, abs_nonneg r, sq_nonneg (|r|-2*h)]
  have hr3 : |r|^3 ≤ 2*h*r^2 := by
    calc
      _ = |r| * r^2 := by rw [← sq_abs r]; ring
      _ ≤ 2*h*r^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
  have hr4 : r^4 ≤ 4*h^2*r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)]
  have hs0 := small_phase_estimates hh hh32 hr
  have hs : Real.sin r-r*Real.cos r ≤ |r|^3/3 :=
    (le_abs_self _).trans (abs_sin_sub_mul_cos_le_cube r)
  have hs' : w*(Real.sin r-r*Real.cos r) ≤ (2/3 : ℝ)*h*r^2 := by
    have ha := mul_le_mul_of_nonneg_left hs hw0
    have hbase : |r|^3/3 ≤ (2/3 : ℝ)*h*r^2 := by
      calc
        _ ≤ (2*h*r^2)/3 := div_le_div_of_nonneg_right hr3 (by norm_num)
        _ = _ := by ring
    have hb := mul_le_mul_of_nonneg_left hbase hw0
    have hc := mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ (2/3 : ℝ)*h*r^2)
    nlinarith only [ha, hb, hc]
  have hlow : w*r^2 - w*r^4/6 ≤ w*r*Real.sin r := by
    nlinarith only [mul_le_mul_of_nonneg_left hs0.2.2.1 hw0]
  have hw4 : w*r^4 ≤ 4*h^2*r^2 := by
    have ha := mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ r^4)
    nlinarith only [ha, hr4]
  have hsin : w*Real.sin r ≤ 2*h := by
    have ha : Real.sin r ≤ 2*h := (le_abs_self _).trans ((Real.abs_sin_le_abs).trans hr)
    have hb := mul_le_mul_of_nonneg_left ha hw0
    have hc := mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ 2*h)
    nlinarith only [hb, hc]
  have hquad : w*(a^2+b^2)*Real.sin r ≤ 2*h*(a^2+b^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hsin (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  change 2*w*(2-2*r+a^2+b^2)*Real.sin r ≤
      4*w*r*Real.cos r-4*w*r^2+((8/3 : ℝ)*h+(8/3 : ℝ)*h^2)*r^2+4*h*(a^2+b^2)
  linear_combination 4*hs' + 4*hlow + (2/3 : ℝ)*hw4 + 2*hquad

theorem bulk_opposite_cost_le {w a b h : ℝ} (hw0 : 0 ≤ w)
    (hh : 0 ≤ h) (hh32 : h ≤ 1/32) (hd : |a-b| ≤ 2*h) :
    -w*(4+(a+b)^2)*Real.cos (a-b) ≤ -(4-8*h^2)*w := by
  have hs := small_phase_estimates hh hh32 hd
  have h1 := mul_nonneg (sq_nonneg (a+b)) hs.2.2.2.2.le
  have h2 : 4-8*h^2 ≤ (4+(a+b)^2)*Real.cos (a-b) := by
    nlinarith only [h1, hs.2.2.2.1]
  nlinarith only [mul_le_mul_of_nonneg_left h2 hw0]

end Kuramoto
