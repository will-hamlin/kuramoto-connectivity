import Kuramoto.IdealGlobal
import Kuramoto.Repair
import Kuramoto.Perturbation
import Mathlib.Tactic.FinCases

namespace Kuramoto.Exceptional
open scoped BigOperators

/-- The ideal contribution of a single quarter point. -/
noncomputable def quarterCost (j : Fin 4) (φ x y : ℝ) : ℝ :=
  Real.cos (quarterPhase j-φ)*Perturbation.shiftedDistanceSq x y
    (Real.cos (quarterPhase j)) (Real.sin (quarterPhase j)) 0

theorem quarterCost_abs_le (j : Fin 4) (φ x y : ℝ) (hunit : x^2+y^2=1) :
    |quarterCost j φ x y| ≤ 4 :=
  Perturbation.base_cost_abs_le x y (Real.cos (quarterPhase j)) (Real.sin (quarterPhase j))
    (quarterPhase j-φ) hunit (Real.cos_sq_add_sin_sq _)

theorem sum_quarterCost (w : Fin 4 → ℝ) (φ x y : ℝ) :
    (∑ j, w j*quarterCost j φ x y) =
      fourPointCost (w 0) (w 1) (w 2) (w 3) (Real.sin φ) (Real.cos φ) x y := by
  simp [Fin.sum_univ_succ, quarterCost, quarterPhase, Perturbation.shiftedDistanceSq,
    fourPointCost, Real.cos_sub, Real.sin_neg, Real.cos_neg]
  ring

/-- Quantified ideal contribution after repairing approximately balanced
weights. The target is still a genuine unit-vector cost, not an assumed
spectral inequality. -/
theorem approximate_ideal_circular (w : Fin 4 → ℝ) (φ h ρ α β η τ : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1/4)
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hρτ : ρ ≤ τ) (hατ : α ≤ τ) (hβτ : β ≤ τ) (hητ : η ≤ τ)
    (hτ : τ ≤ 1/288)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/4+ρ)
    (hmass : 3/4-η-β ≤ ∑ j, w j)
    (himb : |Real.sin φ*(w 2-w 0)+Real.cos φ*(w 1-w 3)| ≤ α+β)
    (hfar : ∀ j : Fin 4, ¬ NearPhase φ (quarterPhase j) (h/2)) :
    ∃ x y : ℝ, x^2+y^2=1 ∧
      (∑ j, w j*quarterCost j φ x y) ≤ -h^2/320000+16*ρ+4*Real.sqrt 2*(α+β) := by
  obtain ⟨v₀,v₁,v₂,v₃,hv₀,hv₁,hv₂,hv₃,hbal,hcost⟩ :=
    Repair.repair_expanded_weights (w 0) (w 1) (w 2) (w 3) ρ (Real.sin φ) (Real.cos φ)
      hρ (hw 0) (hw 1) (hw 2) (hw 3) (Real.sin_sq_add_cos_sq φ)
  have hroot : Real.sqrt (2 : ℝ) ≤ 3/2 := by
    have heq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hcost' : |v₀-w 0|+|v₁-w 1|+|v₂-w 2|+|v₃-w 3| ≤ 4*ρ+Real.sqrt 2*(α+β) := by
    exact hcost.trans (add_le_add_left (mul_le_mul_of_nonneg_left himb (Real.sqrt_nonneg 2)) _)
  have hcostτ : |v₀-w 0|+|v₁-w 1|+|v₂-w 2|+|v₃-w 3| ≤ 7*τ := by
    have hr := mul_le_mul_of_nonneg_right hroot (add_nonneg hα hβ)
    nlinarith only [hcost', hr, hρτ, hατ, hβτ]
  have hmass' : 3/4-η-β ≤ w 0+w 1+w 2+w 3 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hmass
  have hvtotal : 23/32 ≤ v₀+v₁+v₂+v₃ := by
    have he₀ := neg_le_abs (v₀-w 0)
    have he₁ := neg_le_abs (v₁-w 1)
    have he₂ := neg_le_abs (v₂-w 2)
    have he₃ := neg_le_abs (v₃-w 3)
    linarith only [he₀,he₁,he₂,he₃,hcostτ,hmass',hητ,hβτ,hτ]
  obtain ⟨x,y,hunit,hideal⟩ := ideal_circular v₀ v₁ v₂ v₃ φ h hh hhmax hv₀ hv₁ hv₂ hv₃ hvtotal hfar
    (by nlinarith only [hbal])
  let v : Fin 4 → ℝ := ![v₀,v₁,v₂,v₃]
  have hrepair := Perturbation.weight_repair_error (Finset.univ : Finset (Fin 4)) w v
    (fun j => quarterCost j φ x y) (fun j _ => quarterCost_abs_le j φ x y hunit)
  have hmovement : (∑ j, |w j-v j|) ≤ 4*ρ+Real.sqrt 2*(α+β) := by
    simpa [v, Fin.sum_univ_succ, abs_sub_comm, add_assoc] using hcost'
  have hideal' : (∑ j, v j*quarterCost j φ x y) ≤ -h^2/320000 := by
    rw [sum_quarterCost]
    simpa [v] using hideal
  refine ⟨x,y,hunit,?_⟩
  have hside := le_abs_self ((∑ j, w j*quarterCost j φ x y)-(∑ j, v j*quarterCost j φ x y))
  nlinarith only [hside,hrepair,hmovement,hideal']

end Kuramoto.Exceptional
