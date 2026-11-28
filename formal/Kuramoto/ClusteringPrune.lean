import Kuramoto.ClusteringCombinatorics

/-! Actual pruning of the complement graph using the cosine defect. -/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem cosineDefect_even (x : ℝ) : cosineDefect (-x) = cosineDefect x := by
  simp [cosineDefect]

theorem cosineDefect_add_two_nonneg (x : ℝ) : 0 ≤ cosineDefect x+2 := by
  have hl := Real.neg_one_le_cos x
  have hu := Real.cos_le_one x
  have hh := mul_nonneg (by linarith : 0 ≤ 1+Real.cos x)
    (by linarith : 0 ≤ 2-Real.cos x)
  unfold cosineDefect
  nlinarith only [hh]

/-- Keep exactly those complement edges with small antipodal defect. -/
noncomputable def prunedComplement (G : SimpleGraph V) (θ : V → ℝ) (t : ℝ) :
    SimpleGraph V where
  Adj u v := Gᶜ.Adj u v ∧ cosineDefect (θ u-θ v)+2 ≤ t
  symm := by
    intro u v huv
    refine ⟨Gᶜ.symm huv.1, ?_⟩
    simpa only [show θ v-θ u = -(θ u-θ v) by ring, cosineDefect_even] using huv.2
  loopless := by
    intro u hu
    exact Gᶜ.loopless u hu.1

theorem prunedComplement_le (G : SimpleGraph V) (θ : V → ℝ) (t : ℝ) :
    prunedComplement G θ t ≤ Gᶜ := fun _ _ h => h.1

noncomputable def degreeSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := ∑ u, (G.degree u : ℝ)

theorem sum_adj_indicator_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (∑ v, if G.Adj u v then (1 : ℝ) else 0) = G.degree u := by
  have he : (∑ v ∈ G.neighborFinset u, (1 : ℝ)) =
      ∑ v, if G.Adj u v then (1 : ℝ) else 0 := by
    simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  simpa using he.symm

noncomputable def complementDefectSum (G : SimpleGraph V) (θ : V → ℝ) : ℝ :=
  ∑ u, ∑ v, if Gᶜ.Adj u v then cosineDefect (θ u-θ v)+2 else 0

theorem complementDefectSum_nonneg (G : SimpleGraph V) (θ : V → ℝ) :
    0 ≤ complementDefectSum G θ := by
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact cosineDefect_add_two_nonneg _
  · rfl

theorem complementDefectSum_eq (G : SimpleGraph V) (θ : V → ℝ) :
    complementDefectSum G θ =
      (∑ u, ∑ v, if G.Adj u v then 0 else cosineDefect (θ u-θ v)) + 2*degreeSum Gᶜ := by
  have hpoint (u v : V) :
      (if Gᶜ.Adj u v then cosineDefect (θ u-θ v)+2 else 0) =
      (if G.Adj u v then 0 else cosineDefect (θ u-θ v)) +
        2*(if Gᶜ.Adj u v then (1 : ℝ) else 0) := by
    by_cases heq : u = v
    · subst v
      simp [cosineDefect]
    · by_cases hadj : G.Adj u v <;> simp [SimpleGraph.compl_adj, heq, hadj]
  simp only [complementDefectSum]
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, sum_adj_indicator_eq_degree]
  rfl

/-- Every discarded ordered edge pays at least the threshold in total defect. -/
theorem pruning_degree_loss (G : SimpleGraph V) (θ : V → ℝ) (t : ℝ) :
    t*(degreeSum Gᶜ-degreeSum (prunedComplement G θ t)) ≤ complementDefectSum G θ := by
  have hpoint (u v : V) :
      t*((if Gᶜ.Adj u v then (1 : ℝ) else 0) -
          (if (prunedComplement G θ t).Adj u v then (1 : ℝ) else 0)) ≤
        (if Gᶜ.Adj u v then cosineDefect (θ u-θ v)+2 else 0) := by
    by_cases hadj : Gᶜ.Adj u v
    · by_cases hsmall : cosineDefect (θ u-θ v)+2 ≤ t
      · simp only [hadj, prunedComplement, hsmall, and_self, if_true, sub_self, mul_zero]
        exact cosineDefect_add_two_nonneg _
      · simp only [hadj, prunedComplement, hsmall, and_false, if_true, if_false,
          sub_zero, mul_one]
        exact (lt_of_not_ge hsmall).le
    · simp only [prunedComplement, hadj, false_and, if_false, sub_self, mul_zero, le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint u v))
  simpa only [complementDefectSum, degreeSum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_adj_indicator_eq_degree] using hsum

theorem degreeSum_le_of_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℝ}
    (h : ∀ u, (G.degree u : ℝ) ≤ D) : degreeSum G ≤ (Fintype.card V : ℝ)*D := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun u _ => h u)
  simpa [degreeSum] using hs

theorem complement_degreeSum_lower {G : SimpleGraph V} {θ : V → ℝ} {γ : ℝ}
    (h : IsLocalMin (energy G) θ)
    (hfirst : momentSquare θ 1 ≤ γ^2*(Fintype.card V : ℝ)^2) :
    (1/4-γ^2/2)*(Fintype.card V : ℝ)^2 ≤ degreeSum Gᶜ := by
  have hc := localMin_complement_cosineDefect_le h
  have hd := complementDefectSum_nonneg G θ
  rw [complementDefectSum_eq] at hd
  have hm : 0 ≤ momentSquare θ 2 := by
    unfold momentSquare
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith only [hc, hd, hm, hfirst]

theorem complement_defect_upper {G : SimpleGraph V} {θ : V → ℝ} {γ : ℝ}
    (h : IsLocalMin (energy G) θ)
    (hfirst : momentSquare θ 1 ≤ γ^2*(Fintype.card V : ℝ)^2)
    (hdegree : ∀ u, (Gᶜ.degree u : ℝ) ≤ (1/4+γ)*(Fintype.card V : ℝ)) :
    complementDefectSum G θ ≤ (γ^2+2*γ)*(Fintype.card V : ℝ)^2 := by
  have hc := localMin_complement_cosineDefect_le h
  have hd := degreeSum_le_of_degree_le Gᶜ hdegree
  have hm : 0 ≤ momentSquare θ 2 := by
    unfold momentSquare
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [complementDefectSum_eq]
  nlinarith only [hc, hd, hm, hfirst]

/-- Quantitative degree mass remaining after pruning at the angular threshold. -/
theorem pruned_degreeSum_lower {G : SimpleGraph V} {θ : V → ℝ} {γ w : ℝ}
    (hγ : 0 ≤ γ) (hγ2 : γ ≤ 2) (hw : 0 < w)
    (h : IsLocalMin (energy G) θ)
    (hfirst : momentSquare θ 1 ≤ γ^2*(Fintype.card V : ℝ)^2)
    (hdegree : ∀ u, (Gᶜ.degree u : ℝ) ≤ (1/4+γ)*(Fintype.card V : ℝ)) :
    (1/4-γ^2/2-32*γ/w^2)*(Fintype.card V : ℝ)^2 ≤
      degreeSum (prunedComplement G θ (w^2/8)) := by
  have hlower := complement_degreeSum_lower h hfirst
  have hupper := complement_defect_upper h hfirst hdegree
  have hloss := pruning_degree_loss G θ (w^2/8)
  have hn2 : 0 ≤ (Fintype.card V : ℝ)^2 := sq_nonneg _
  have hg : γ^2+2*γ ≤ 4*γ := by nlinarith only [hγ, hγ2]
  have hupper' : complementDefectSum G θ ≤ 4*γ*(Fintype.card V : ℝ)^2 :=
    hupper.trans (mul_le_mul_of_nonneg_right hg hn2)
  have hdiff : degreeSum Gᶜ-degreeSum (prunedComplement G θ (w^2/8)) ≤
      32*γ*(Fintype.card V : ℝ)^2/w^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hw)).2
    nlinarith only [hloss, hupper']
  have hdiff' : degreeSum Gᶜ-degreeSum (prunedComplement G θ (w^2/8)) ≤
      (32*γ/w^2)*(Fintype.card V : ℝ)^2 := by
    convert hdiff using 1 <;> ring
  calc
    _ = (1/4-γ^2/2)*(Fintype.card V : ℝ)^2 - (32*γ/w^2)*(Fintype.card V : ℝ)^2 := by ring
    _ ≤ _ := by linarith only [hlower, hdiff']

end Kuramoto
