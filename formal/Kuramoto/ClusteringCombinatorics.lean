import Kuramoto.Proposition

/-! Finite counting lemmas used in quantitative cluster extraction. -/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- Finite Markov bound, retaining the exact cardinality rather than asymptotics. -/
theorem card_mul_le_sum_of_lower_bound (s t : Finset V) (f : V → ℝ) (c : ℝ)
    (hts : t ⊆ s) (hf : ∀ v ∈ s, 0 ≤ f v) (hc : ∀ v ∈ t, c ≤ f v) :
    (t.card : ℝ)*c ≤ ∑ v ∈ s, f v := by
  calc
    (t.card : ℝ)*c = ∑ v ∈ t, c := by simp
    _ ≤ ∑ v ∈ t, f v := Finset.sum_le_sum hc
    _ ≤ ∑ v ∈ s, f v := Finset.sum_le_sum_of_subset_of_nonneg hts (fun v hv _ => hf v hv)

/-- The deficit calculation controlling vertices whose degree is too small. -/
theorem low_degree_card_bound (H : SimpleGraph V) [DecidableRel H.Adj] (U L T : ℝ)
    (hmax : ∀ v, (H.degree v : ℝ) ≤ U)
    (hsum : L*(Fintype.card V : ℝ) ≤ ∑ v, (H.degree v : ℝ)) :
    ((Finset.univ.filter (fun v => (H.degree v : ℝ) < T)).card : ℝ)*(U-T) ≤
      (U-L)*(Fintype.card V : ℝ) := by
  let bad := Finset.univ.filter (fun v => (H.degree v : ℝ) < T)
  have hmarkov := card_mul_le_sum_of_lower_bound Finset.univ bad
    (fun v => U-(H.degree v : ℝ)) (U-T) (Finset.filter_subset _ _)
    (fun v _ => sub_nonneg.mpr (hmax v)) (fun v hv => by
      have ht := (Finset.mem_filter.mp hv).2
      change U-T ≤ U-(H.degree v : ℝ)
      linarith)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hmarkov
  change (bad.card : ℝ)*(U-T) ≤ (U-L)*(Fintype.card V : ℝ)
  nlinarith only [hmarkov, hsum]

theorem exists_good_vertex (bad : Finset V) (hbad : bad.card < Fintype.card V) :
    ∃ u : V, u ∉ bad := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset V).card by simpa using hbad)
  exact ⟨u, hu⟩

theorem exists_good_neighbor (H : SimpleGraph V) [DecidableRel H.Adj] (bad : Finset V) (u : V)
    (hdeg : bad.card < H.degree u) : ∃ v, H.Adj u v ∧ v ∉ bad := by
  obtain ⟨v, hv, hgood⟩ := Finset.exists_mem_not_mem_of_card_lt_card
    (show bad.card < (H.neighborFinset u).card from hdeg)
  exact ⟨v, (H.mem_neighborFinset _ _).mp hv, hgood⟩

theorem exists_good_edge (H : SimpleGraph V) [DecidableRel H.Adj] (bad : Finset V)
    (hbad : bad.card < Fintype.card V)
    (hdeg : ∀ u, u ∉ bad → bad.card < H.degree u) :
    ∃ u v, u ∉ bad ∧ v ∉ bad ∧ H.Adj u v := by
  obtain ⟨u, hu⟩ := exists_good_vertex bad hbad
  obtain ⟨v, huv, hv⟩ := exists_good_neighbor H bad u (hdeg u hu)
  exact ⟨u, v, hu, hv, huv⟩

/-- There is a candidate outside two excluded sets whenever the cardinality gap
is strict; no large-n premise is needed. -/
theorem exists_mem_avoiding_two (R bad far : Finset V)
    (hcard : bad.card + far.card < R.card) :
    ∃ u, u ∈ R ∧ u ∉ bad ∧ u ∉ far := by
  have hu : (bad ∪ far).card < R.card :=
    (Finset.card_union_le bad far).trans_lt hcard
  obtain ⟨u, hR, hout⟩ := Finset.exists_mem_not_mem_of_card_lt_card hu
  exact ⟨u, hR, fun hb => hout (Finset.mem_union.mpr (Or.inl hb)),
    fun hf => hout (Finset.mem_union.mpr (Or.inr hf))⟩

end Kuramoto
