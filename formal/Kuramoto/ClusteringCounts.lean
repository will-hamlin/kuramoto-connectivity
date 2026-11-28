import Kuramoto.ClusteringPrune
import Kuramoto.Constants

/-! Exact counting margins for the mission's fixed clustering parameters. -/

open scoped BigOperators Classical

namespace Kuramoto

namespace Parameters

noncomputable def degreeError : ℝ := γ^2/2+32*γ/w^2

theorem epsilon_pos : 0 < ε := by norm_num [ε]
theorem gamma_pos : 0 < γ := by norm_num [γ]
theorem gamma_le_two : γ ≤ 2 := by norm_num [γ]
theorem w_pos : 0 < w := by norm_num [w, ε]
theorem r_pos : 0 < r := by norm_num [r, ε]
theorem bad_degree_margin : γ+degreeError < (γ+r)/1024 := by
  norm_num [degreeError, γ, r, w, ε]
theorem quarter_test_margin : 8*(4*r+γ+8*w^2)/ε^2 < 1/16 := by
  norm_num [r, w, ε, γ]
theorem final_arc_radius : ε/2+2*w ≤ ε := by norm_num [w, ε]

end Parameters

variable {V : Type*} [Fintype V]

noncomputable def lowDegreeVertices (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  Finset.univ.filter (fun u => (H.degree u : ℝ) < (1/4-Parameters.r)*(Fintype.card V : ℝ))

theorem degree_ge_of_not_low (H : SimpleGraph V) [DecidableRel H.Adj] {u : V}
    (hu : u ∉ lowDegreeVertices H) :
    (1/4-Parameters.r)*(Fintype.card V : ℝ) ≤ (H.degree u : ℝ) := by
  simpa only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hu

theorem low_degree_vertices_few (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 0 < (Fintype.card V : ℝ))
    (hmax : ∀ u, (H.degree u : ℝ) ≤ (1/4+Parameters.γ)*(Fintype.card V : ℝ))
    (hsum : (1/4-Parameters.degreeError)*(Fintype.card V : ℝ)^2 ≤ degreeSum H) :
    ((lowDegreeVertices H).card : ℝ) < (Fintype.card V : ℝ)/1024 := by
  let n : ℝ := Fintype.card V
  let B : ℝ := (lowDegreeVertices H).card
  have hsum' : ((1/4-Parameters.degreeError)*n)*n ≤ ∑ u, (H.degree u : ℝ) := by
    change _ ≤ degreeSum H
    nlinarith only [hsum]
  have hh := low_degree_card_bound H ((1/4+Parameters.γ)*n)
    ((1/4-Parameters.degreeError)*n) ((1/4-Parameters.r)*n) hmax hsum'
  change B*((1/4+Parameters.γ)*n-(1/4-Parameters.r)*n) ≤
    ((1/4+Parameters.γ)*n-(1/4-Parameters.degreeError)*n)*n at hh
  have hcancel : B*(Parameters.γ+Parameters.r) ≤ (Parameters.γ+Parameters.degreeError)*n := by
    apply (mul_le_mul_right hn).mp
    nlinarith only [hh]
  have hstrict := mul_lt_mul_of_pos_right Parameters.bad_degree_margin hn
  have hpos : 0 < Parameters.γ+Parameters.r := add_pos Parameters.gamma_pos Parameters.r_pos
  change B < n/1024
  nlinarith only [hcancel, hstrict, hpos]

theorem good_degree_exceeds_bad_card (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 0 < (Fintype.card V : ℝ))
    (hbad : ((lowDegreeVertices H).card : ℝ) < (Fintype.card V : ℝ)/1024)
    {u : V} (hu : u ∉ lowDegreeVertices H) :
    (lowDegreeVertices H).card < H.degree u := by
  have hu' := degree_ge_of_not_low H hu
  have hmargin := mul_lt_mul_of_pos_right Parameters.good_degree hn
  have hreal : ((lowDegreeVertices H).card : ℝ) < (H.degree u : ℝ) := by
    nlinarith only [hbad, hu', hmargin, hn]
  exact_mod_cast hreal

theorem low_degree_vertices_not_all (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 0 < (Fintype.card V : ℝ))
    (hbad : ((lowDegreeVertices H).card : ℝ) < (Fintype.card V : ℝ)/1024) :
    (lowDegreeVertices H).card < Fintype.card V := by
  have hh : ((lowDegreeVertices H).card : ℝ) < (Fintype.card V : ℝ) := by
    linarith
  exact_mod_cast hh

end Kuramoto
