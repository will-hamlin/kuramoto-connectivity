import Kuramoto.ClusteringRemainder
import Kuramoto.FourArcSets
import Kuramoto.GraphOrderParameters

/-! Quantitative construction of four large narrow phase arcs from an actual
local minimum. All parameters are the fixed exact mission constants. -/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem four_arcs_of_small_moments {G : SimpleGraph V} {θ : V → ℝ}
    (hn : 0 < (Fintype.card V : ℝ))
    (h : IsLocalMin (energy G) θ)
    (hp : (3/4 : ℝ)-Parameters.γ ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ))
    (hm1 : momentSquare θ 1 ≤ Parameters.γ^2*(Fintype.card V : ℝ)^2)
    (hm2 : momentSquare θ 2 ≤ Parameters.γ^2*(Fintype.card V : ℝ)^2) :
    ∃ (c : ℝ) (S : Fin 4 → Finset V),
      (∀ j, (1/4-Parameters.ε)*(Fintype.card V : ℝ) ≤ ((S j).card : ℝ)) ∧
      (∀ j x, x ∈ S j → NearPhase (θ x) (c+quarterPhase j) Parameters.ε) ∧
      Pairwise (fun j k => Disjoint (S j) (S k)) := by
  let n : ℝ := Fintype.card V
  let H := prunedComplement G θ (Parameters.w^2/8)
  let bad := lowDegreeVertices H
  have hdegree (u : V) : (Gᶜ.degree u : ℝ) ≤ (1/4+Parameters.γ)*n := by
    have hh := complement_degree_le_of_internal_connectivity G hn hp u
    change (Gᶜ.degree u : ℝ) ≤ n*(1-(3/4-Parameters.γ)) at hh
    convert hh using 1 <;> ring
  have hmax (u : V) : (H.degree u : ℝ) ≤ (1/4+Parameters.γ)*n := by
    have hh : H.degree u ≤ Gᶜ.degree u :=
      SimpleGraph.degree_le_of_le (v := u) (prunedComplement_le G θ (Parameters.w^2/8))
    exact (Nat.cast_le.mpr hh).trans (hdegree u)
  have hsum : (1/4-Parameters.degreeError)*n^2 ≤ degreeSum H := by
    have hh := pruned_degreeSum_lower Parameters.gamma_pos.le Parameters.gamma_le_two
      Parameters.w_pos h hm1 hdegree
    dsimp [Parameters.degreeError]
    convert hh using 1 <;> ring
  have hbad : (bad.card : ℝ) < n/1024 := low_degree_vertices_few H hn hmax hsum
  have hgooddegree (u : V) (hu : u ∉ bad) : bad.card < H.degree u :=
    good_degree_exceeds_bad_card H hn hbad hu
  obtain ⟨u, v, hu, hv, huv⟩ := exists_good_edge H bad
    (low_degree_vertices_not_all H hn hbad) hgooddegree
  let T := H.neighborFinset v ∪ H.neighborFinset u
  let R := Finset.univ \ T
  have hwsmall : 3*Parameters.w < Real.pi := by
    have hw : Parameters.w < 1/16 := by norm_num [Parameters.w, Parameters.ε]
    linarith [Real.pi_gt_three]
  have hdisjoint : Disjoint (H.neighborFinset v) (H.neighborFinset u) :=
    first_neighbor_arcs_disjoint Parameters.w_pos.le hwsmall huv
  have hTcard : (T.card : ℝ) = (H.degree v : ℝ)+(H.degree u : ℝ) := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hdisjoint]
    simp
  have hTlower : (1/2-2*Parameters.r)*n ≤ (T.card : ℝ) := by
    have hu' := degree_ge_of_not_low H hu
    have hv' := degree_ge_of_not_low H hv
    rw [hTcard]
    nlinarith only [hu', hv']
  have hTupper : (T.card : ℝ) ≤ (1/2+2*Parameters.γ)*n := by
    rw [hTcard]
    nlinarith only [hmax u, hmax v]
  have hRcard : (R.card : ℝ)+(T.card : ℝ) = n := by
    simpa only [R, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n]
      using Finset.sum_sdiff (f := fun _ : V => (1 : ℝ)) (Finset.subset_univ T)
  have hRlarge : n/4 < (R.card : ℝ) := by
    have hh := mul_lt_mul_of_pos_right Parameters.remaining_vertices hn
    nlinarith only [hTupper, hRcard, hh]
  obtain ⟨h0, h2⟩ := first_neighbor_arcs Parameters.w_pos.le huv
  have hTphase (x : V) (hx : x ∈ T) :
      1-8*Parameters.w^2 ≤ Real.cos (2*(θ x-θ u)) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · have hh := nearPhase_cos_two_lower
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Parameters.w_pos.le) (h0 x hx)
      nlinarith only [hh]
    · have hh := nearPhase_cos_two_lower Parameters.w_pos.le (h2 x hx)
      rw [cos_two_sub_antipode] at hh
      nlinarith only [hh, sq_nonneg Parameters.w]
  have hRdefect : (∑ x ∈ R, (1+Real.cos (2*(θ x-θ u)))) ≤
      (4*Parameters.r+Parameters.γ+8*Parameters.w^2)*n :=
    remaining_quarter_defect_bound T Parameters.gamma_pos.le hm2 hTlower hTphase
  let far := farQuarterVertices θ (θ u) R
  have hfar : (far.card : ℝ) < n/16 := far_quarter_vertices_few R hn hRdefect
  have havoid : bad.card+far.card < R.card := by
    have hh : (bad.card : ℝ)+(far.card : ℝ) < (R.card : ℝ) := by
      nlinarith only [hbad, hfar, hRlarge, hn]
    exact_mod_cast hh
  obtain ⟨p, hpR, hpgood, hpfar⟩ := exists_mem_avoiding_two R bad far havoid
  obtain ⟨q, hpq, hqgood⟩ := exists_good_neighbor H bad p (hgooddegree p hpgood)
  have hquarter := near_quarter_of_not_far hpR hpfar
  obtain ⟨S, hcard, hnear, hpair⟩ := four_neighbor_arcs huv hpq hu hv hpgood hqgood hquarter
  exact ⟨θ u, S, hcard, hnear, hpair⟩

/-- Full graph-to-four-arcs statement at the exact clustering connectivity gap. -/
theorem four_arcs_of_dense_nonsynchronized_localMin {G : SimpleGraph V} {θ : V → ℝ}
    (hn : 0 < (Fintype.card V : ℝ))
    (h : IsLocalMin (energy G) θ) (hns : ¬Synchronized θ)
    (hp : (3/4 : ℝ)-Parameters.ηcl ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) :
    ∃ (c : ℝ) (S : Fin 4 → Finset V),
      (∀ j, (1/4-Parameters.ε)*(Fintype.card V : ℝ) ≤ ((S j).card : ℝ)) ∧
      (∀ j x, x ∈ S j → NearPhase (θ x) (c+quarterPhase j) Parameters.ε) ∧
      Pairwise (fun j k => Disjoint (S j) (S k)) := by
  have he : 0 ≤ Parameters.ηcl := by norm_num [Parameters.ηcl]
  have hh := graph_order_parameter_estimate hn he Parameters.order_parameter_domain h hns hp
  have hcoef : (33/4 : ℝ)*Parameters.ηcl ≤ Parameters.γ^2 := by
    norm_num [Parameters.ηcl, Parameters.γ]
  have hscaled := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (Fintype.card V : ℝ))
  have hm1 : momentSquare θ 1 ≤ Parameters.γ^2*(Fintype.card V : ℝ)^2 := by
    nlinarith only [hh, hscaled, momentSquare_nonneg θ 1, momentSquare_nonneg θ 2]
  have hm2 : momentSquare θ 2 ≤ Parameters.γ^2*(Fintype.card V : ℝ)^2 := by
    nlinarith only [hh, hscaled, momentSquare_nonneg θ 1]
  have hp' : (3/4 : ℝ)-Parameters.γ ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ) := by
    linarith [Parameters.degree_allowance]
  exact four_arcs_of_small_moments hn h hp' hm1 hm2

end Kuramoto
