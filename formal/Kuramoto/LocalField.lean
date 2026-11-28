import Kuramoto.Semicircle
import Kuramoto.Stability
import Kuramoto.Connectivity

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- Equilibrium identifies the real projection of the closed-neighbor field. -/
theorem equilibrium_closed_cos_sum {G : SimpleGraph V} {θ : V → ℝ}
    (heq : Equilibrium G θ) (u : V) :
    Real.cos (θ u) + (∑ v, if G.Adj u v then Real.cos (θ v) else 0) =
      Real.cos (θ u) * (1 + ∑ v, if G.Adj u v then Real.cos (θ u - θ v) else 0) := by
  have hp (v : V) : Real.cos (θ v) =
      Real.cos (θ u) * Real.cos (θ u - θ v) -
        Real.sin (θ u) * Real.sin (θ v - θ u) := by
    have hh := Real.cos_add (θ v - θ u) (θ u)
    rw [sub_add_cancel] at hh
    have hcos : Real.cos (θ v - θ u) = Real.cos (θ u - θ v) := by
      rw [show θ v - θ u = -(θ u - θ v) by ring, Real.cos_neg]
    rw [hcos] at hh
    nlinarith
  have hs : (∑ v, if G.Adj u v then Real.cos (θ v) else 0) =
      Real.cos (θ u) * (∑ v, if G.Adj u v then Real.cos (θ u - θ v) else 0) -
        Real.sin (θ u) * (∑ v, if G.Adj u v then Real.sin (θ v - θ u) else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj u v
    · simp only [h, if_true]
      exact hp v
    · simp [h]
  rw [hs, heq u]
  ring

theorem cosine_sum_decomposition (G : SimpleGraph V) (θ : V → ℝ) (u : V) :
    (∑ v, Real.cos (θ v)) = Real.cos (θ u) +
      (∑ v, if G.Adj u v then Real.cos (θ v) else 0) +
      (∑ v ∈ Gᶜ.neighborFinset u, Real.cos (θ v)) := by
  have hp (v : V) : Real.cos (θ v) =
      (if v = u then Real.cos (θ u) else 0) +
      (if G.Adj u v then Real.cos (θ v) else 0) +
      (if Gᶜ.Adj u v then Real.cos (θ v) else 0) := by
    by_cases huv : u = v
    · subst v
      simp
    · have hvu : v ≠ u := Ne.symm huv
      by_cases h : G.Adj u v <;> simp [huv, hvu, h, SimpleGraph.compl_adj]
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  calc
    _ = ∑ v, ((if v = u then Real.cos (θ u) else 0) +
        (if G.Adj u v then Real.cos (θ v) else 0) +
        (if Gᶜ.Adj u v then Real.cos (θ v) else 0)) := Finset.sum_congr rfl (fun v _ => hp v)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem localMin_total_cos_le_complement_degree_of_cos_nonpos
    {G : SimpleGraph V} {θ : V → ℝ} (h : IsLocalMin (energy G) θ)
    (u : V) (hcos : Real.cos (θ u) ≤ 0) :
    (∑ v, Real.cos (θ v)) ≤ (Gᶜ.degree u : ℝ) := by
  have hclosed := equilibrium_closed_cos_sum (equilibrium_of_localMin h) u
  have hfield := localMin_looped_localField_ge_one h u
  have hnonpos : Real.cos (θ u) *
      (1 + ∑ v, if G.Adj u v then Real.cos (θ u - θ v) else 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcos (by linarith)
  have hmissing : (∑ v ∈ Gᶜ.neighborFinset u, Real.cos (θ v)) ≤ (Gᶜ.degree u : ℝ) := by
    calc
      _ ≤ ∑ v ∈ Gᶜ.neighborFinset u, (1 : ℝ) :=
        Finset.sum_le_sum (fun v _ => Real.cos_le_one _)
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hdecomp := cosine_sum_decomposition G θ u
  linarith

theorem complement_degree_le_card_sub_minDegree_sub_one (G : SimpleGraph V) (u : V) :
    (Gᶜ.degree u : ℝ) ≤ (Fintype.card V : ℝ) - (G.minDegree : ℝ) - 1 := by
  have hlt := G.degree_lt_card_verts u
  have hn : 1 ≤ Fintype.card V := by omega
  have hd : G.degree u ≤ Fintype.card V - 1 := by omega
  have hm : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by
    exact_mod_cast G.minDegree_le_degree u
  rw [G.degree_compl, Nat.cast_sub hd, Nat.cast_sub hn, Nat.cast_one]
  linarith

/-- Source inequality (9), before normalizing by the number of vertices.
The proof uses only local minimality and connectedness, and needs no phase gauge. -/
theorem localMin_cos_sum_le_of_not_synchronized
    {G : SimpleGraph V} {θ : V → ℝ} (hc : G.Connected)
    (h : IsLocalMin (energy G) θ) (hns : ¬Synchronized θ) :
    (∑ v, Real.cos (θ v)) ≤ (Fintype.card V : ℝ) - (G.minDegree : ℝ) - 1 := by
  by_contra hh
  have hlarge := lt_of_not_ge hh
  have hcos (u : V) : 0 < Real.cos (θ u) := by
    by_contra hle
    have hs := localMin_total_cos_le_complement_degree_of_cos_nonpos h u (le_of_not_gt hle)
    have hd := complement_degree_le_card_sub_minDegree_sub_one G u
    linarith
  exact hns (equilibrium_synchronized_of_cos_pos hc (equilibrium_of_localMin h) hcos)

end Kuramoto
