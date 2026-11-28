import Kuramoto.ClusteringGeometry
import Kuramoto.ClusteringCounts

/-! Construct four large disjoint arc sets from two suitable retained edges. -/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem four_neighbor_arcs {G : SimpleGraph V} {θ : V → ℝ} {u v p q : V}
    (huv : (prunedComplement G θ (Parameters.w^2/8)).Adj u v)
    (hpq : (prunedComplement G θ (Parameters.w^2/8)).Adj p q)
    (hu : u ∉ lowDegreeVertices (prunedComplement G θ (Parameters.w^2/8)))
    (hv : v ∉ lowDegreeVertices (prunedComplement G θ (Parameters.w^2/8)))
    (hp : p ∉ lowDegreeVertices (prunedComplement G θ (Parameters.w^2/8)))
    (hq : q ∉ lowDegreeVertices (prunedComplement G θ (Parameters.w^2/8)))
    (hquarter : NearPhase (θ p) (θ u+Real.pi/2) (Parameters.ε/2) ∨
      NearPhase (θ p) (θ u-Real.pi/2) (Parameters.ε/2)) :
    ∃ S : Fin 4 → Finset V,
      (∀ j, (1/4-Parameters.ε)*(Fintype.card V : ℝ) ≤ ((S j).card : ℝ)) ∧
      (∀ j x, x ∈ S j → NearPhase (θ x) (θ u+quarterPhase j) Parameters.ε) ∧
      Pairwise (fun j k => Disjoint (S j) (S k)) := by
  let H := prunedComplement G θ (Parameters.w^2/8)
  have hc (z : V) (hz : z ∉ lowDegreeVertices H) :
      (1/4-Parameters.ε)*(Fintype.card V : ℝ) ≤ ((H.neighborFinset z).card : ℝ) := by
    have hd := degree_ge_of_not_low H hz
    have hr := mul_le_mul_of_nonneg_right Parameters.retained_degree_error
      (show 0 ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _)
    change _ ≤ (H.degree z : ℝ)
    nlinarith only [hd, hr]
  have heps := Parameters.epsilon_pos
  have hrad := Parameters.final_arc_radius
  have hw := Parameters.w_pos
  have hsep : 2*Parameters.ε < Real.pi/2 := by
    have he := Parameters.epsilon_domain
    linarith [Real.pi_gt_three]
  obtain ⟨h0, h2⟩ := first_neighbor_arcs hw.le huv
  obtain ⟨hp0, hp2⟩ := first_neighbor_arcs hw.le hpq
  have h0ε (x : V) (hx : x ∈ H.neighborFinset v) : NearPhase (θ x) (θ u) Parameters.ε :=
    nearPhase_mono (h0 x hx) (by linarith)
  have h2ε (x : V) (hx : x ∈ H.neighborFinset u) : NearPhase (θ x) (θ u+Real.pi) Parameters.ε :=
    nearPhase_mono (h2 x hx) (by linarith)
  have hpair_disjoint (S : Fin 4 → Finset V)
      (hS : ∀ j x, x ∈ S j → NearPhase (θ x) (θ u+quarterPhase j) Parameters.ε) :
      Pairwise (fun j k => Disjoint (S j) (S k)) := by
    intro j k hjk
    exact disjoint_quarter_arcs hjk hsep (hS j) (hS k)
  rcases hquarter with hplus | hminus
  · let S : Fin 4 → Finset V := ![H.neighborFinset v, H.neighborFinset q,
        H.neighborFinset u, H.neighborFinset p]
    have h1ε (x : V) (hx : x ∈ H.neighborFinset q) :
        NearPhase (θ x) (θ u+Real.pi/2) Parameters.ε :=
      nearPhase_mono (nearPhase_triangle (hp0 x hx) hplus) (by linarith)
    have h3ε (x : V) (hx : x ∈ H.neighborFinset p) :
        NearPhase (θ x) (θ u-Real.pi/2) Parameters.ε := by
      have hh := nearPhase_triangle (hp2 x hx) (nearPhase_add_right hplus Real.pi)
      have heq : (((θ u+Real.pi/2)+Real.pi : ℝ) : Real.Angle) =
          ((θ u-Real.pi/2 : ℝ) : Real.Angle) := by
        apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
        exact ⟨1, by norm_num; ring⟩
      unfold NearPhase at hh ⊢
      rw [heq] at hh
      exact hh.trans (by linarith)
    have hS : ∀ j x, x ∈ S j → NearPhase (θ x) (θ u+quarterPhase j) Parameters.ε := by
      intro j x hx
      fin_cases j
      · simpa [S, quarterPhase] using h0ε x hx
      · simpa [S, quarterPhase] using h1ε x hx
      · simpa [S, quarterPhase] using h2ε x hx
      · simpa [S, quarterPhase, sub_eq_add_neg] using h3ε x hx
    refine ⟨S, ?_, hS, hpair_disjoint S hS⟩
    intro j
    fin_cases j
    · simpa [S] using hc v hv
    · simpa [S] using hc q hq
    · simpa [S] using hc u hu
    · simpa [S] using hc p hp
  · let S : Fin 4 → Finset V := ![H.neighborFinset v, H.neighborFinset p,
        H.neighborFinset u, H.neighborFinset q]
    have h3ε (x : V) (hx : x ∈ H.neighborFinset q) :
        NearPhase (θ x) (θ u-Real.pi/2) Parameters.ε :=
      nearPhase_mono (nearPhase_triangle (hp0 x hx) hminus) (by linarith)
    have h1ε (x : V) (hx : x ∈ H.neighborFinset p) :
        NearPhase (θ x) (θ u+Real.pi/2) Parameters.ε := by
      have hh := nearPhase_triangle (hp2 x hx) (nearPhase_add_right hminus Real.pi)
      have heq : (θ u-Real.pi/2)+Real.pi = θ u+Real.pi/2 := by ring
      rw [heq] at hh
      exact nearPhase_mono hh (by linarith)
    have hS : ∀ j x, x ∈ S j → NearPhase (θ x) (θ u+quarterPhase j) Parameters.ε := by
      intro j x hx
      fin_cases j
      · simpa [S, quarterPhase] using h0ε x hx
      · simpa [S, quarterPhase] using h1ε x hx
      · simpa [S, quarterPhase] using h2ε x hx
      · simpa [S, quarterPhase, sub_eq_add_neg] using h3ε x hx
    refine ⟨S, ?_, hS, hpair_disjoint S hS⟩
    intro j
    fin_cases j
    · simpa [S] using hc v hv
    · simpa [S] using hc p hp
    · simpa [S] using hc u hu
    · simpa [S] using hc q hq

end Kuramoto
