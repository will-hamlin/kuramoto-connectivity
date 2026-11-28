import Kuramoto.PhaseGeometry
import Kuramoto.Trigonometry
import Mathlib.Tactic.FinCases

/-! Exact test-vector identities before summing the bulk block. -/
namespace Kuramoto

def NextQuarter (j k : Fin 4) : Prop :=
  (j=0 ∧ k=1) ∨ (j=1 ∧ k=2) ∨ (j=2 ∧ k=3) ∨ (j=3 ∧ k=0)

instance (j k : Fin 4) : Decidable (NextQuarter j k) := inferInstanceAs (Decidable
  ((j=0 ∧ k=1) ∨ (j=1 ∧ k=2) ∨ (j=2 ∧ k=3) ∨ (j=3 ∧ k=0)))

noncomputable def bulkRe (j : Fin 4) (t : ℝ) : ℝ :=
  Real.cos (quarterPhase j)-t*Real.sin (quarterPhase j)

noncomputable def bulkIm (j : Fin 4) (t : ℝ) : ℝ :=
  Real.sin (quarterPhase j)+t*Real.cos (quarterPhase j)

theorem bulk_test_norm_sq (j : Fin 4) (t : ℝ) :
    bulkRe j t ^ 2 + bulkIm j t ^ 2 = 1+t^2 := by
  fin_cases j <;> simp [bulkRe,bulkIm,quarterPhase,Fin.reduceFinMk] <;> ring

theorem bulk_pair_norm_sq (j k : Fin 4) (a b : ℝ) :
    (bulkRe j a-bulkRe k b)^2+(bulkIm j a-bulkIm k b)^2 =
    if j=k then (a-b)^2 else
    if NextQuarter j k then 2-2*(a-b)+a^2+b^2 else
    if NextQuarter k j then 2+2*(a-b)+a^2+b^2 else 4+(a+b)^2 := by
  fin_cases j <;> fin_cases k <;>
    simp [bulkRe,bulkIm,quarterPhase,NextQuarter,Fin.reduceFinMk] <;> ring

theorem quarter_cos_difference (j k : Fin 4) (a b : ℝ) :
    Real.cos ((quarterPhase j+a)-(quarterPhase k+b)) =
    if j=k then Real.cos (a-b) else
    if NextQuarter j k then Real.sin (a-b) else
    if NextQuarter k j then -Real.sin (a-b) else -Real.cos (a-b) := by
  fin_cases j <;> fin_cases k <;>
    simp [quarterPhase,NextQuarter,Fin.reduceFinMk,Real.cos_sub,Real.cos_add,
      Real.sin_add,Real.sin_sub] <;> ring

theorem bulk_pair_cost (j k : Fin 4) (a b : ℝ) :
    Real.cos ((quarterPhase j+a)-(quarterPhase k+b)) *
      ((bulkRe j a-bulkRe k b)^2+(bulkIm j a-bulkIm k b)^2) =
    if j=k then (a-b)^2*Real.cos (a-b) else
    if NextQuarter j k then (2-2*(a-b)+a^2+b^2)*Real.sin (a-b) else
    if NextQuarter k j then -(2+2*(a-b)+a^2+b^2)*Real.sin (a-b) else
      -(4+(a+b)^2)*Real.cos (a-b) := by
  rw [quarter_cos_difference,bulk_pair_norm_sq]
  split
  · ring
  · split
    · ring
    · split <;> ring

theorem next_quarter_asymm {j k : Fin 4} (h : NextQuarter j k) : ¬ NextQuarter k j := by
  fin_cases j <;> fin_cases k <;> simp_all [NextQuarter,Fin.reduceFinMk]

theorem next_quarter_ne {j k : Fin 4} (h : NextQuarter j k) : j ≠ k := by
  fin_cases j <;> fin_cases k <;> simp_all [NextQuarter,Fin.reduceFinMk]

theorem small_phase_estimates {r h : ℝ} (hh : 0 ≤ h) (hh32 : h ≤ 1/32)
    (hr : |r| ≤ 2*h) :
    0 ≤ r*Real.sin r ∧ r*Real.sin r ≤ r^2 ∧
      r^2-r^4/6 ≤ r*Real.sin r ∧ 1-2*h^2 ≤ Real.cos r ∧ 0 < Real.cos r := by
  have hs := abs_sin_sub_le_cube r
  have hsin := Real.abs_sin_le_abs (x := r)
  have habs : |r|^2 = r^2 := sq_abs r
  have hmul : |r*(Real.sin r-r)| ≤ r^4/6 := by
    rw [abs_mul]
    calc
      |r| * |Real.sin r-r| ≤ |r| * (|r|^3/6) := mul_le_mul_of_nonneg_left hs (abs_nonneg r)
      _ = r^4/6 := by rw [show |r| * (|r|^3/6) = (|r|^2)^2/6 by ring,habs]; ring
  have hlower := neg_le_of_abs_le hmul
  have hupper : r*Real.sin r ≤ r^2 := by
    calc
      r*Real.sin r ≤ |r*Real.sin r| := le_abs_self _
      _ = |r| * |Real.sin r| := abs_mul _ _
      _ ≤ |r| * |r| := mul_le_mul_of_nonneg_left hsin (abs_nonneg r)
      _ = r^2 := by rw [← sq,habs]
  have hr2 : r^2 ≤ 4*h^2 := by nlinarith [sq_nonneg (|r|-2*h),abs_nonneg r]
  have hh2 : h^2 ≤ (1/32 : ℝ)^2 := by nlinarith
  have hrsmall : r^2 ≤ 1 := by nlinarith
  have hr4 : r^4 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hrsmall)]
  have hc : 1-2*h^2 ≤ Real.cos r := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := r)]
  refine ⟨?_,hupper,?_,hc,?_⟩ <;> nlinarith [sq_nonneg r]

end Kuramoto
