import Kuramoto.Basic
import Kuramoto.PhaseGeometry
import Kuramoto.FourCluster
import Mathlib.Tactic.FinCases

namespace Kuramoto
open scoped BigOperators Topology
open Filter

def pairMask (j k r s : Fin 4) : ℝ :=
  if (r=j ∧ s=k) ∨ (r=k ∧ s=j) then 1 else 0

theorem pairMask_nonneg (j k r s : Fin 4) : 0 ≤ pairMask j k r s := by
  unfold pairMask
  split <;> norm_num

theorem quarter_pair_identity (j k : Fin 4) (x : Fin 4 → ℝ) :
    -(Real.cos ((quarterPhase j+x j)-(quarterPhase k+x k)) -
        Real.cos (quarterPhase j-quarterPhase k)) =
    -Real.sin (x 0-x 1)*pairMask 0 1 j k -
    Real.sin (x 1-x 2)*pairMask 1 2 j k -
    Real.sin (x 2-x 3)*pairMask 2 3 j k +
    Real.sin (x 0-x 3)*pairMask 0 3 j k +
    (Real.cos (x 0-x 2)-1)*pairMask 0 2 j k +
    (Real.cos (x 1-x 3)-1)*pairMask 1 3 j k := by
  fin_cases j <;> fin_cases k <;>
    simp [quarterPhase, pairMask, Fin.reduceFinMk, Real.cos_sub, Real.cos_add,
      Real.sin_add, Real.sin_sub] <;>
    nlinarith [Real.sin_sq_add_cos_sq (x 0), Real.sin_sq_add_cos_sq (x 1),
      Real.sin_sq_add_cos_sq (x 2), Real.sin_sq_add_cos_sq (x 3)]

variable {V : Type*} [Fintype V]

noncomputable def betweenMass (G : SimpleGraph V) (label : V → Fin 4) (j k : Fin 4) : ℝ := by
  classical
  exact (1/2 : ℝ) * ∑ u, ∑ v, if G.Adj u v then pairMask j k (label u) (label v) else 0

theorem betweenMass_nonneg (G : SimpleGraph V) (label : V → Fin 4) (j k : Fin 4) :
    0 ≤ betweenMass G label j k := by
  classical
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro u hu
  apply Finset.sum_nonneg
  intro v hv
  split
  · exact pairMask_nonneg _ _ _ _
  · exact le_rfl

noncomputable def quarterLift (label : V → Fin 4) (x : Fin 4 → ℝ) : V → ℝ :=
  fun u => quarterPhase (label u)+x (label u)

theorem continuous_quarterLift (label : V → Fin 4) : Continuous (quarterLift label) := by
  apply continuous_pi
  intro u
  exact continuous_const.add (continuous_apply (label u))

theorem quarter_energy_identity (G : SimpleGraph V) (label : V → Fin 4) (x : Fin 4 → ℝ) :
    energy G (quarterLift label x) = energy G (quarterLift label 0) +
      fourEnergy (betweenMass G label 0 1) (betweenMass G label 1 2)
        (betweenMass G label 2 3) (betweenMass G label 0 3)
        (betweenMass G label 0 2) (betweenMass G label 1 3) x -
      fourEnergy (betweenMass G label 0 1) (betweenMass G label 1 2)
        (betweenMass G label 2 3) (betweenMass G label 0 3)
        (betweenMass G label 0 2) (betweenMass G label 1 3) 0 := by
  classical
  have hpair (u v : V) :
      -( (if G.Adj u v then Real.cos ((quarterPhase (label u)+x (label u))-
          (quarterPhase (label v)+x (label v))) else 0) -
        (if G.Adj u v then Real.cos (quarterPhase (label u)-quarterPhase (label v)) else 0)) =
      -Real.sin (x 0-x 1)*(if G.Adj u v then pairMask 0 1 (label u) (label v) else 0) -
      Real.sin (x 1-x 2)*(if G.Adj u v then pairMask 1 2 (label u) (label v) else 0) -
      Real.sin (x 2-x 3)*(if G.Adj u v then pairMask 2 3 (label u) (label v) else 0) +
      Real.sin (x 0-x 3)*(if G.Adj u v then pairMask 0 3 (label u) (label v) else 0) +
      (Real.cos (x 0-x 2)-1)*(if G.Adj u v then pairMask 0 2 (label u) (label v) else 0) +
      (Real.cos (x 1-x 3)-1)*(if G.Adj u v then pairMask 1 3 (label u) (label v) else 0) := by
    by_cases he : G.Adj u v
    · simpa only [he, if_true] using quarter_pair_identity (label u) (label v) x
    · simp [he]
  have hsum := congrArg (fun f : V → V → ℝ => ∑ u, ∑ v, f u v)
    (funext fun u => funext fun v => hpair u v)
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum
  simp only [energy, quarterLift, fourEnergy, betweenMass, Pi.zero_apply,
    add_zero, sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_sub, sub_zero,
    zero_add, mul_one]
  nlinarith only [hsum]

theorem localMin_quarter_masses_zero {G : SimpleGraph V} {label : V → Fin 4}
    (h : IsLocalMin (energy G) (quarterLift label 0)) :
    betweenMass G label 0 1 = 0 ∧ betweenMass G label 1 2 = 0 ∧
    betweenMass G label 2 3 = 0 ∧ betweenMass G label 0 3 = 0 ∧
    betweenMass G label 0 2 = 0 ∧ betweenMass G label 1 3 = 0 := by
  have hh := h.comp_continuous (continuous_quarterLift label).continuousAt
  have hm : IsLocalMin
      (fourEnergy (betweenMass G label 0 1) (betweenMass G label 1 2)
        (betweenMass G label 2 3) (betweenMass G label 0 3)
        (betweenMass G label 0 2) (betweenMass G label 1 3)) 0 := by
    change ∀ᶠ x in nhds (0 : Fin 4 → ℝ), _
    filter_upwards [hh] with x hx
    change energy G (quarterLift label 0) ≤ energy G (quarterLift label x) at hx
    rw [quarter_energy_identity G label x] at hx
    linarith
  exact fourEnergy_all_masses_zero (betweenMass_nonneg G label 0 1)
    (betweenMass_nonneg G label 0 2) (betweenMass_nonneg G label 1 3) hm

theorem betweenMass_symm (G : SimpleGraph V) (label : V → Fin 4) (j k : Fin 4) :
    betweenMass G label j k = betweenMass G label k j := by
  classical
  simp only [betweenMass, pairMask, or_comm]

theorem betweenMass_pos_of_adj {G : SimpleGraph V} (label : V → Fin 4)
    {u v : V} (huv : G.Adj u v) : 0 < betweenMass G label (label u) (label v) := by
  classical
  have he : (1 : ℝ) ≤ ∑ a, ∑ b,
      if G.Adj a b then pairMask (label u) (label v) (label a) (label b) else 0 := by
    calc
      1 = (if G.Adj u v then pairMask (label u) (label v) (label u) (label v) else 0) := by
        simp [huv, pairMask]
      _ ≤ ∑ b, if G.Adj u b then pairMask (label u) (label v) (label u) (label b) else 0 := by
        apply Finset.single_le_sum (s := Finset.univ) (f := fun b =>
          if G.Adj u b then pairMask (label u) (label v) (label u) (label b) else 0)
        · intro b hb
          split
          · exact pairMask_nonneg _ _ _ _
          · exact le_rfl
        · exact Finset.mem_univ _
      _ ≤ ∑ a, ∑ b, if G.Adj a b then pairMask (label u) (label v) (label a) (label b) else 0 := by
        apply Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b,
          if G.Adj a b then pairMask (label u) (label v) (label a) (label b) else 0)
        · intro a ha
          apply Finset.sum_nonneg
          intro b hb
          split
          · exact pairMask_nonneg _ _ _ _
          · exact le_rfl
        · exact Finset.mem_univ _
  dsimp [betweenMass]
  linarith

/-- The degenerate exact four-cluster obstruction is eliminated at graph level. -/
theorem localMin_quarter_edges_same {G : SimpleGraph V} {label : V → Fin 4}
    (h : IsLocalMin (energy G) (quarterLift label 0)) {u v : V} (huv : G.Adj u v) :
    label u = label v := by
  obtain ⟨h01,h12,h23,h03,h02,h13⟩ := localMin_quarter_masses_zero h
  have h10 := (betweenMass_symm G label 1 0).trans h01
  have h21 := (betweenMass_symm G label 2 1).trans h12
  have h32 := (betweenMass_symm G label 3 2).trans h23
  have h30 := (betweenMass_symm G label 3 0).trans h03
  have h20 := (betweenMass_symm G label 2 0).trans h02
  have h31 := (betweenMass_symm G label 3 1).trans h13
  have hpos := betweenMass_pos_of_adj label huv
  generalize hj : label u = j at hpos ⊢
  generalize hk : label v = k at hpos ⊢
  fin_cases j <;> fin_cases k <;> first
    | rfl
    | exact False.elim (hpos.ne' h01)
    | exact False.elim (hpos.ne' h12)
    | exact False.elim (hpos.ne' h23)
    | exact False.elim (hpos.ne' h03)
    | exact False.elim (hpos.ne' h02)
    | exact False.elim (hpos.ne' h13)
    | exact False.elim (hpos.ne' h10)
    | exact False.elim (hpos.ne' h21)
    | exact False.elim (hpos.ne' h32)
    | exact False.elim (hpos.ne' h30)
    | exact False.elim (hpos.ne' h20)
    | exact False.elim (hpos.ne' h31)

end Kuramoto
