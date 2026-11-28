import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Kuramoto.Perturbation
open scoped BigOperators

/-- Squared Euclidean distance from z to a(1+i t), in real coordinates. -/
def shiftedDistanceSq (zr zi ar ai t : ℝ) : ℝ :=
  (zr-ar+ai*t)^2+(zi-ai-ar*t)^2

/-- One-Lipschitz cosine, derived from the exact subtraction identity. -/
theorem abs_cos_sub_le (x y : ℝ) : |Real.cos x-Real.cos y| ≤ |x-y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    2*|Real.sin ((x+y)/2)| * |Real.sin ((x-y)/2)| ≤ 2*1*|(x-y)/2| := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
        Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)
    _ = |x-y| := by rw [abs_div]; norm_num; ring

/-- The analogous sine estimate is used in the equilibrium imbalance bound. -/
theorem abs_sin_sub_le (x y : ℝ) : |Real.sin x-Real.sin y| ≤ |x-y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul]
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  calc
    2*|Real.sin ((x-y)/2)| * |Real.cos ((x+y)/2)| ≤ 2*|(x-y)/2| * 1 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = |x-y| := by rw [abs_div]; norm_num; ring

theorem unit_det_bound (zr zi ar ai : ℝ)
    (hz : zr^2+zi^2=1) (ha : ar^2+ai^2=1) :
    |zr*ai-zi*ar| ≤ 1 := by
  have hid : (zr*ar+zi*ai)^2+(zr*ai-zi*ar)^2=1 := by
    calc
      _ = (zr^2+zi^2)*(ar^2+ai^2) := by ring
      _ = 1 := by rw [hz, ha]; norm_num
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  nlinarith only [hid, sq_nonneg (zr*ar+zi*ai)]

theorem unit_distance_bound (zr zi ar ai : ℝ)
    (hz : zr^2+zi^2=1) (ha : ar^2+ai^2=1) :
    0 ≤ shiftedDistanceSq zr zi ar ai 0 ∧ shiftedDistanceSq zr zi ar ai 0 ≤ 4 := by
  unfold shiftedDistanceSq
  constructor
  · positivity
  · nlinarith only [hz, ha, sq_nonneg (zr+ar), sq_nonneg (zi+ai)]

/-- The special tangent perturbation has an error at most 3|t|. This is
stronger than the 5|t| triangle estimate in the analytic manuscript. -/
theorem distance_error (zr zi ar ai t : ℝ)
    (hz : zr^2+zi^2=1) (ha : ar^2+ai^2=1) (ht : |t| ≤ 1) :
    |shiftedDistanceSq zr zi ar ai t-shiftedDistanceSq zr zi ar ai 0| ≤ 3*|t| := by
  have hid : shiftedDistanceSq zr zi ar ai t-shiftedDistanceSq zr zi ar ai 0 =
      2*t*(zr*ai-zi*ar)+t^2 := by
    unfold shiftedDistanceSq
    nlinarith only [congrArg (fun x : ℝ => x*t^2) ha]
  have hdet := unit_det_bound zr zi ar ai hz ha
  have ht2 : t^2 ≤ |t| := by
    have hh := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
    rw [← sq, sq_abs] at hh
    simpa using hh
  rw [hid]
  calc
    |2*t*(zr*ai-zi*ar)+t^2| ≤ |2*t*(zr*ai-zi*ar)|+|t^2| := abs_add_le _ _
    _ = 2*|t| * |zr*ai-zi*ar|+t^2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
      norm_num
    _ ≤ 2*|t|+|t| := by
      have hh := mul_le_mul_of_nonneg_left hdet (show 0 ≤ 2*|t| by positivity)
      linarith only [hh, ht2]
    _ = 3*|t| := by ring

/-- H5, with its exact trigonometric and unit-vector hypotheses. -/
theorem pointwise_cost_error (zr zi ar ai d t : ℝ)
    (hz : zr^2+zi^2=1) (ha : ar^2+ai^2=1) (ht : |t| ≤ 1) :
    |Real.cos (d+t)*shiftedDistanceSq zr zi ar ai t
      -Real.cos d*shiftedDistanceSq zr zi ar ai 0| ≤ 9*|t| := by
  have hdist := unit_distance_bound zr zi ar ai hz ha
  have herror := distance_error zr zi ar ai t hz ha ht
  have hcos : |Real.cos (d+t)-Real.cos d| ≤ |t| := by
    simpa only [add_sub_cancel_left] using abs_cos_sub_le (d+t) d
  have hid : Real.cos (d+t)*shiftedDistanceSq zr zi ar ai t
      -Real.cos d*shiftedDistanceSq zr zi ar ai 0 =
      Real.cos (d+t)*(shiftedDistanceSq zr zi ar ai t-shiftedDistanceSq zr zi ar ai 0)
      +(Real.cos (d+t)-Real.cos d)*shiftedDistanceSq zr zi ar ai 0 := by ring
  rw [hid]
  calc
    _ ≤ |Real.cos (d+t)*(shiftedDistanceSq zr zi ar ai t-shiftedDistanceSq zr zi ar ai 0)|
      +|(Real.cos (d+t)-Real.cos d)*shiftedDistanceSq zr zi ar ai 0| := abs_add_le _ _
    _ = |Real.cos (d+t)| * |shiftedDistanceSq zr zi ar ai t-shiftedDistanceSq zr zi ar ai 0|
      +|Real.cos (d+t)-Real.cos d| * shiftedDistanceSq zr zi ar ai 0 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdist.1]
    _ ≤ 1*(3*|t|)+|t| * 4 := by
      apply add_le_add
      · exact mul_le_mul (Real.abs_cos_le_one _) herror (abs_nonneg _) (by norm_num)
      · exact mul_le_mul hcos hdist.2 hdist.1 (abs_nonneg _)
    _ ≤ 9*|t| := by nlinarith only [abs_nonneg t]

/-- Weighted finite sums preserve a pointwise error bound. -/
theorem weighted_error_sum {I : Type*} (S : Finset I) (w f g e : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (herr : ∀ i ∈ S, |f i-g i| ≤ e i) :
    |(∑ i ∈ S, w i*f i)-(∑ i ∈ S, w i*g i)| ≤ ∑ i ∈ S, w i*e i := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i*f i-w i*g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, w i*e i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (herr i hi) (hw i hi)

/-- Summed H5 for an actual finite weighted row, without normalization. -/
theorem row_cost_error {I : Type*} (S : Finset I) (w ar ai d t : I → ℝ) (zr zi : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : zr^2+zi^2=1)
    (ha : ∀ i ∈ S, (ar i)^2+(ai i)^2=1) (ht : ∀ i ∈ S, |t i| ≤ 1) :
    |(∑ i ∈ S, w i*(Real.cos (d i+t i)*shiftedDistanceSq zr zi (ar i) (ai i) (t i)))
      -(∑ i ∈ S, w i*(Real.cos (d i)*shiftedDistanceSq zr zi (ar i) (ai i) 0))|
      ≤ 9*(∑ i ∈ S, w i*|t i|) := by
  calc
    _ ≤ ∑ i ∈ S, w i*(9*|t i|) := weighted_error_sum S w _ _ _ hw
      (fun i hi => pointwise_cost_error zr zi (ar i) (ai i) (d i) (t i) hz (ha i hi) (ht i hi))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- No row contains more than the total absolute offsets when its weights
are at most one. -/
theorem weighted_offset_le {I : Type*} (S : Finset I) (w t : I → ℝ)
    (hw : ∀ i ∈ S, w i ≤ 1) :
    (∑ i ∈ S, w i*|t i|) ≤ ∑ i ∈ S, |t i| := by
  apply Finset.sum_le_sum
  intro i hi
  simpa using mul_le_mul_of_nonneg_right (hw i hi) (abs_nonneg (t i))

/-- Uniform magnitude of an unperturbed unit-point contribution. -/
theorem base_cost_abs_le (zr zi ar ai d : ℝ)
    (hz : zr^2+zi^2=1) (ha : ar^2+ai^2=1) :
    |Real.cos d*shiftedDistanceSq zr zi ar ai 0| ≤ 4 := by
  have hb := unit_distance_bound zr zi ar ai hz ha
  rw [abs_mul, abs_of_nonneg hb.1]
  calc
    _ ≤ 1*4 := mul_le_mul (Real.abs_cos_le_one d) hb.2 hb.1 (by norm_num)
    _ = 4 := by norm_num

/-- A repair of weights costs at most four times its L1 movement whenever
all individual ideal contributions have magnitude at most four. -/
theorem weight_repair_error {I : Type*} (S : Finset I) (w v f : I → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 4) :
    |(∑ i ∈ S, w i*f i)-(∑ i ∈ S, v i*f i)| ≤ 4*(∑ i ∈ S, |w i-v i|) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, |w i*f i-v i*f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, 4*|w i-v i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sub_mul, abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg (w i-v i))]

/-- The phase component of the row imbalance uses the true sine function. -/
theorem row_phase_error {I : Type*} (S : Finset I) (w d t : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    |(∑ i ∈ S, w i*Real.sin (d i+t i))-(∑ i ∈ S, w i*Real.sin (d i))|
      ≤ ∑ i ∈ S, w i*|t i| := by
  apply weighted_error_sum S w _ _ _ hw
  intro i hi
  simpa only [add_sub_cancel_left] using abs_sin_sub_le (d i+t i) (d i)

end Kuramoto.Perturbation

