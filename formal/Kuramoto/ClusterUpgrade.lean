import Kuramoto.ClusterData
import Kuramoto.ClusteringGeometry
import Kuramoto.Constants

namespace Kuramoto
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

noncomputable def arcLabel (θ : V → ℝ) (h : ℝ) (v : V) : Fin 4 :=
  if hv : ∃ j, NearPhase (θ v) (quarterPhase j) h then Classical.choose hv else 0

noncomputable def saturatedData (θ : V → ℝ) (h : ℝ) : ClusterData V where
  bulk := Finset.univ.filter (fun v => ∃ j, NearPhase (θ v) (quarterPhase j) h)
  label := arcLabel θ h
  offset := fun v => ((θ v-quarterPhase (arcLabel θ h v) : ℝ) : Real.Angle).toReal

theorem mem_saturated_bulk (θ : V → ℝ) (h : ℝ) (v : V) :
    v ∈ (saturatedData θ h).bulk ↔ ∃ j, NearPhase (θ v) (quarterPhase j) h := by
  simp [saturatedData]

theorem arcLabel_near {θ : V → ℝ} {h : ℝ} {v : V}
    (hv : v ∈ (saturatedData θ h).bulk) : NearPhase (θ v) (quarterPhase (arcLabel θ h v)) h := by
  have hh := (mem_saturated_bulk θ h v).mp hv
  simpa only [arcLabel,dif_pos hh] using Classical.choose_spec hh

theorem arcLabel_eq {θ : V → ℝ} {h : ℝ} (hsmall : 2*h < Real.pi/2)
    {v : V} {j : Fin 4} (hj : NearPhase (θ v) (quarterPhase j) h) : arcLabel θ h v = j := by
  have hv : v ∈ (saturatedData θ h).bulk := (mem_saturated_bulk θ h v).mpr ⟨j,hj⟩
  by_contra hne
  have hsep := quarter_phase_separation hne
  have hclose := nearPhase_triangle (nearPhase_symm (arcLabel_near hv)) hj
  change dist (quarterPhase (arcLabel θ h v) : Real.Angle) (quarterPhase j : Real.Angle) ≤ h+h at hclose
  linarith

theorem saturated_phase_eq (θ : V → ℝ) (h : ℝ) (v : V) :
    (θ v : Real.Angle) =
      ((quarterPhase ((saturatedData θ h).label v)+(saturatedData θ h).offset v : ℝ) : Real.Angle) := by
  simp only [saturatedData,Real.Angle.coe_add,Real.Angle.coe_toReal,Real.Angle.coe_sub]
  abel

theorem saturated_offset_bound {θ : V → ℝ} {h : ℝ} {v : V}
    (hv : v ∈ (saturatedData θ h).bulk) : |(saturatedData θ h).offset v| ≤ h :=
  (nearPhase_iff_abs_toReal _ _ _).mp (arcLabel_near hv)

theorem saturated_small_offset {θ : V → ℝ} {h ε : ℝ} (hsmall : 2*h < Real.pi/2)
    (heh : ε ≤ h) {v : V} {j : Fin 4} (hj : NearPhase (θ v) (quarterPhase j) ε) :
    v ∈ (saturatedData θ h).cluster j ∧ |(saturatedData θ h).offset v| ≤ ε := by
  have hh := nearPhase_mono hj heh
  have hv := (mem_saturated_bulk θ h v).mpr ⟨j,hh⟩
  have hl := arcLabel_eq hsmall hh
  constructor
  · exact Finset.mem_filter.mpr ⟨hv,hl⟩
  · simpa only [saturatedData,hl] using (nearPhase_iff_abs_toReal _ _ _).mp hj

theorem sum_cluster_cards (d : ClusterData V) :
    (∑ j, ((d.cluster j).card : ℝ)) = (d.bulk.card : ℝ) := by
  have hh := Finset.sum_fiberwise d.bulk d.label (fun _ => (1 : ℝ))
  simpa [ClusterData.cluster] using hh

theorem card_lower_of_four_fibers (B : Finset V) (label : V → Fin 4) (n ε : ℝ)
    (hlo : ∀ j, (1/4-ε)*n ≤ ((B.filter (fun v => label v=j)).card : ℝ)) :
    (1-4*ε)*n ≤ (B.card : ℝ) := by
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hlo j)
  have hsum := Finset.sum_fiberwise B label (fun _ => (1 : ℝ))
  have hcards : (∑ j, ((B.filter (fun v => label v=j)).card : ℝ)) = (B.card : ℝ) := by
    simpa using hsum
  rw [hcards] at hh
  norm_num at hh
  nlinarith only [hh]

theorem four_fiber_card_upper (m : Fin 4 → ℝ) (n ε : ℝ)
    (hlo : ∀ j, (1/4-ε)*n ≤ m j) (hsum : (∑ j, m j) ≤ n) (j : Fin 4) :
    m j ≤ (1/4+3*ε)*n := by
  have hs : m 0+m 1+m 2+m 3 ≤ n := by simpa [Fin.sum_univ_succ,add_assoc] using hsum
  fin_cases j
  · change m 0 ≤ (1/4+3*ε)*n
    nlinarith [hlo 1,hlo 2,hlo 3]
  · change m 1 ≤ (1/4+3*ε)*n
    nlinarith [hlo 0,hlo 2,hlo 3]
  · change m 2 ≤ (1/4+3*ε)*n
    nlinarith [hlo 0,hlo 1,hlo 3]
  · change m 3 ≤ (1/4+3*ε)*n
    nlinarith [hlo 0,hlo 1,hlo 2]

/-- Upgrade small arcs to the saturated bulk needed by both analytic tests.
This is specialized to the mission's exact parameters, not an asymptotic claim. -/
theorem saturated_cluster_upgrade (θ : V → ℝ) (S : Fin 4 → Finset V)
    (hn : 0 < (Fintype.card V : ℝ))
    (hsize : ∀ j, (1/4-Parameters.ε)*(Fintype.card V : ℝ) ≤ ((S j).card : ℝ))
    (hnear : ∀ j v, v ∈ S j → NearPhase (θ v) (quarterPhase j) Parameters.ε) :
    Clustered (saturatedData θ Parameters.h) θ Parameters.h Parameters.ρ Parameters.α Parameters.β := by
  let d := saturatedData θ Parameters.h
  let n : ℝ := Fintype.card V
  have hε : 0 ≤ Parameters.ε := by norm_num [Parameters.ε]
  have heh : Parameters.ε ≤ Parameters.h := by norm_num [Parameters.ε,Parameters.h]
  have hsmall : 2*Parameters.h < Real.pi/2 := by
    norm_num [Parameters.h]
    linarith [Real.pi_gt_three]
  have hsub (j : Fin 4) : S j ⊆ d.cluster j := by
    intro v hv
    exact (saturated_small_offset hsmall heh (hnear j v hv)).1
  have hlo (j : Fin 4) : (1/4-Parameters.ε)*n ≤ ((d.cluster j).card : ℝ) :=
    (hsize j).trans (by exact_mod_cast Finset.card_le_card (hsub j))
  have hB : (1-4*Parameters.ε)*n ≤ (d.bulk.card : ℝ) :=
    card_lower_of_four_fibers d.bulk d.label n Parameters.ε hlo
  have hBpos : 0 < (d.bulk.card : ℝ) := by
    have hc : 0 < 1-4*Parameters.ε := by norm_num [Parameters.ε]
    exact (mul_pos hc hn).trans_le hB
  have hBn : (d.bulk.card : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast Finset.card_le_univ d.bulk
  have hupper (j : Fin 4) : ((d.cluster j).card : ℝ) ≤ (1/4+3*Parameters.ε)*n :=
    four_fiber_card_upper (fun j => ((d.cluster j).card : ℝ)) n Parameters.ε hlo
      (by rw [sum_cluster_cards]; exact hBn) j
  let good := d.bulk.filter (fun v => |d.offset v| ≤ Parameters.ε)
  have hgoodsub : good ⊆ d.bulk := Finset.filter_subset _ _
  have hSgood (j : Fin 4) : S j ⊆ good.filter (fun v => d.label v=j) := by
    intro v hv
    obtain ⟨hcl,habs⟩ := saturated_small_offset hsmall heh (hnear j v hv)
    have hm := Finset.mem_filter.mp hcl
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1,habs⟩,hm.2⟩
  have hgood : (1-4*Parameters.ε)*n ≤ (good.card : ℝ) := by
    apply card_lower_of_four_fibers good d.label n Parameters.ε
    intro j
    exact (hsize j).trans (by exact_mod_cast Finset.card_le_card (hSgood j))
  let bad := d.bulk \ good
  have hbadcard : (bad.card : ℝ) = (d.bulk.card : ℝ)-(good.card : ℝ) := by
    rw [Finset.card_sdiff hgoodsub,Nat.cast_sub (Finset.card_le_card hgoodsub)]
  have hbad : (bad.card : ℝ) ≤ 4*Parameters.ε*n := by rw [hbadcard]; linarith
  have hgoodB : (good.card : ℝ) ≤ (d.bulk.card : ℝ) := by exact_mod_cast Finset.card_le_card hgoodsub
  have hsplit : (∑ v ∈ d.bulk, |d.offset v|) =
      (∑ v ∈ good, |d.offset v|)+(∑ v ∈ bad, |d.offset v|) := by
    simpa only [add_comm] using
      (Finset.sum_sdiff (f := fun v => |d.offset v|) hgoodsub).symm
  have hsumgood : (∑ v ∈ good, |d.offset v|) ≤ Parameters.ε*(good.card : ℝ) := by
    calc
      _ ≤ ∑ v ∈ good, Parameters.ε := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ = _ := by simp [mul_comm]
  have hsumbad : (∑ v ∈ bad, |d.offset v|) ≤ Parameters.h*(bad.card : ℝ) := by
    calc
      _ ≤ ∑ v ∈ bad, Parameters.h := Finset.sum_le_sum fun v hv =>
        saturated_offset_bound (Finset.mem_sdiff.mp hv).1
      _ = _ := by simp [mul_comm]
  have hsum : (∑ v ∈ d.bulk, |d.offset v|) ≤
      Parameters.ε*(d.bulk.card : ℝ)+4*Parameters.ε*Parameters.h*n := by
    have hh := mul_le_mul_of_nonneg_left hbad Parameters.h_pos.le
    have hg := mul_le_mul_of_nonneg_left hgoodB hε
    rw [hsplit]
    nlinarith only [hsumgood,hsumbad,hh,hg]
  have hcoef : 0 ≤ Parameters.α/2-Parameters.ε := by norm_num [Parameters.α,Parameters.ε]
  have hnum : 4*Parameters.ε*Parameters.h ≤
      (Parameters.α/2-Parameters.ε)*(1-4*Parameters.ε) := by
    norm_num [Parameters.ε,Parameters.h,Parameters.α]
  have hL1 : (∑ v ∈ d.bulk, |d.offset v|) ≤ Parameters.α/2*(d.bulk.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hB hcoef
    have hh' := mul_le_mul_of_nonneg_right hnum hn.le
    nlinarith only [hsum,hh,hh']
  have hmean : |d.meanOffset| ≤ Parameters.α/2 := by
    rw [ClusterData.meanOffset,abs_div,abs_of_pos hBpos]
    apply (div_le_iff₀ hBpos).mpr
    exact (Finset.abs_sum_le_sum_abs _ _).trans hL1
  have hdev : (∑ v ∈ d.bulk, |d.deviation v|) ≤ Parameters.α*(d.bulk.card : ℝ) := by
    have hh : (∑ v ∈ d.bulk, |d.deviation v|) ≤
        (∑ v ∈ d.bulk, |d.offset v|)+(d.bulk.card : ℝ)*|d.meanOffset| := by
      calc
        _ ≤ ∑ v ∈ d.bulk, (|d.offset v|+|d.meanOffset|) :=
          Finset.sum_le_sum fun v _ => abs_sub _ _
        _ = _ := by simp [Finset.sum_add_distrib]
    have hm := mul_le_mul_of_nonneg_left hmean hBpos.le
    nlinarith only [hh,hL1,hm]
  refine ⟨?_,?_,?_,?_,hmean,hdev,?_,?_⟩
  · intro v hv
    exact saturated_phase_eq θ Parameters.h v
  · intro v hv
    exact saturated_offset_bound hv
  · intro j
    have heρ : Parameters.ε ≤ Parameters.ρ := by norm_num [Parameters.ε,Parameters.ρ]
    have hh := mul_le_mul_of_nonneg_right heρ hn.le
    nlinarith only [hlo j,hh]
  · intro j
    have hh := mul_le_mul_of_nonneg_right Parameters.cluster_mass_error hn.le
    nlinarith only [hupper j,hh]
  · have he := d.bulk_card_add_exceptional_card
    have hh := mul_le_mul_of_nonneg_right Parameters.cluster_exceptional_error hn.le
    dsimp [n] at *
    linarith
  · intro v hv j hj
    exact hv ((mem_saturated_bulk θ Parameters.h v).mpr ⟨j,hj⟩)

end Kuramoto
