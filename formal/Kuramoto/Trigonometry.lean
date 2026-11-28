import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact trigonometric inequalities used by the bulk estimate.
These are analytic lemmas, not a synchronization theorem. -/
namespace Kuramoto

theorem sin_cubic_lower (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => z ^ 3 / 6 - z + Real.sin z)
      (y ^ 2 / 2 - 1 + Real.cos y) y := by
    convert (((hasDerivAt_id y).pow 3).div_const 6 |>.sub (hasDerivAt_id y)).add
      (Real.hasDerivAt_sin y) using 1 <;> simp only [id_eq] <;> ring
  have hm : Monotone (fun z : ℝ => z ^ 3 / 6 - z + Real.sin z) :=
    monotone_of_hasDerivAt_nonneg hd (fun y => by
      change 0 ≤ y ^ 2 / 2 - 1 + Real.cos y
      have := Real.one_sub_sq_div_two_le_cos (x := y)
      linarith)
  have := hm hx
  simp only [zero_pow (by decide : 3 ≠ 0), zero_div, sub_self, Real.sin_zero,
    add_zero] at this
  linarith

theorem abs_sin_sub_le_cube (x : ℝ) :
    |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have positive (y : ℝ) (hy : 0 ≤ y) :
      |Real.sin y - y| ≤ y ^ 3 / 6 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hy))]
    linarith [sin_cubic_lower y hy]
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using positive x hx
  · have := positive (-x) (neg_nonneg.mpr hx)
    have hn : Real.sin (-x) - -x = -(Real.sin x-x) := by rw [Real.sin_neg]; ring
    rw [hn, abs_neg] at this
    simpa only [abs_of_nonpos hx] using this

theorem sin_sub_mul_cos_le_cube (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x - x * Real.cos x ≤ x ^ 3 / 3 := by
  have hd (y : ℝ) : HasDerivAt
      (fun z : ℝ => z ^ 3 / 3 - Real.sin z + z * Real.cos z)
      (y ^ 2 - y * Real.sin y) y := by
    convert ((((hasDerivAt_id y).pow 3).div_const 3).sub
      (Real.hasDerivAt_sin y)).add
      ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y)) using 1 <;> simp only [id_eq] <;> ring
  have hprod (y : ℝ) : y * Real.sin y ≤ y ^ 2 := by
    calc
      y * Real.sin y ≤ |y * Real.sin y| := le_abs_self _
      _ = |y| * |Real.sin y| := abs_mul _ _
      _ ≤ |y| * |y| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg y)
      _ = y ^ 2 := by rw [← sq, sq_abs]
  have hm : Monotone (fun z : ℝ => z ^ 3 / 3 - Real.sin z + z * Real.cos z) :=
    monotone_of_hasDerivAt_nonneg hd (fun y => sub_nonneg.mpr (hprod y))
  have := hm hx
  simp only [zero_pow (by decide : 3 ≠ 0), zero_div, Real.sin_zero, sub_self,
    zero_mul, add_zero] at this
  linarith

theorem abs_sin_sub_mul_cos_le_cube (x : ℝ) :
    |Real.sin x - x * Real.cos x| ≤ |x| ^ 3 / 3 := by
  have positive (y : ℝ) (hy : 0 ≤ y) :
      |Real.sin y - y * Real.cos y| ≤ y ^ 3 / 3 := by
    apply abs_le.mpr
    constructor
    · have hcos := Real.cos_le_one y
      have hprod := mul_le_mul_of_nonneg_left hcos hy
      have hsin := sin_cubic_lower y hy
      nlinarith [pow_nonneg hy 3]
    · exact sin_sub_mul_cos_le_cube y hy
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using positive x hx
  · have := positive (-x) (neg_nonneg.mpr hx)
    have hn : Real.sin (-x) - (-x)*Real.cos (-x) = -(Real.sin x-x*Real.cos x) := by
      rw [Real.sin_neg, Real.cos_neg]; ring
    rw [hn, abs_neg] at this
    simpa only [abs_of_nonpos hx] using this

/-- Angular defect lower bound used when pruning complement edges. -/
theorem antipodal_defect_lower {d : ℝ} (hd : 0 ≤ d) (hdpi : d ≤ Real.pi) :
    d^2/8 ≤ (1-Real.cos d)*(2+Real.cos d) := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x := d) (by simpa [abs_of_nonneg hd])
  have hpi2 : Real.pi^2 < 16 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcoef : (1/8 : ℝ) ≤ 2 / Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg d)
  have hbase : d^2/8 ≤ 1-Real.cos d := by nlinarith
  have hnonneg := sub_nonneg.mpr (Real.cos_le_one d)
  have hfactor : 1 ≤ 2+Real.cos d := by linarith [Real.neg_one_le_cos d]
  calc
    d^2/8 ≤ 1-Real.cos d := hbase
    _ ≤ (1-Real.cos d)*(2+Real.cos d) := by nlinarith

theorem antipodal_defect_identity (d : ℝ) :
    -Real.cos d-(Real.cos d)^2+2 = (1-Real.cos d)*(2+Real.cos d) := by ring

/-- The quarter-turn concentration estimate uses the same Jordan bound. -/
theorem twice_sin_sq_lower {d : ℝ} (hd : 0 ≤ d) (hdpi : d ≤ Real.pi/2) :
    d^2/2 ≤ 2*(Real.sin d)^2 := by
  have hsin := Real.mul_le_sin hd hdpi
  have hcoef : (1/2 : ℝ) ≤ 2/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_four]
  have hmul := mul_le_mul_of_nonneg_right hcoef hd
  have hbound : d/2 ≤ Real.sin d := by nlinarith
  nlinarith [sq_nonneg (Real.sin d-d/2)]

end Kuramoto
