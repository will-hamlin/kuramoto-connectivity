import Kuramoto.MomentIdentity

/-!
Finite Cauchy--Schwarz argument for the source order-parameter proposition.
The rotation is represented by explicit first sine/cosine moment hypotheses.
-/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem sum_abs_cos_sq_add_sum_sin_sq_le_card_sq
    (s : Finset V) (x : V → ℝ) :
    (∑ v ∈ s, |Real.cos (x v)|)^2 + (∑ v ∈ s, Real.sin (x v))^2 ≤
      (s.card : ℝ)^2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun v => |Real.cos (x v)|)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ))
    (fun v => Real.sin (x v))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hc hs
  calc
    _ ≤ (s.card : ℝ) * (∑ v ∈ s, Real.cos (x v)^2) +
        (s.card : ℝ) * (∑ v ∈ s, Real.sin (x v)^2) := add_le_add hc hs
    _ = (s.card : ℝ)^2 := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [Real.cos_sq_add_sin_sq]
      simp [pow_two]

noncomputable def missingCosSum (G : SimpleGraph V) (θ : V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ Gᶜ.neighborFinset u, |Real.cos (θ u-θ v)|

theorem missingCosSum_nonneg (G : SimpleGraph V) (θ : V → ℝ) (u : V) :
    0 ≤ missingCosSum G θ u :=
  Finset.sum_nonneg (fun v _ => abs_nonneg _)

/-- Equilibrium identifies the missing-neighbor sine sum after fixing the rotation. -/
theorem missing_sine_sum {G : SimpleGraph V} {θ : V → ℝ} {a : ℝ}
    (h : IsLocalMin (energy G) θ)
    (hsin : (∑ v, Real.sin (θ v)) = 0)
    (hcos : (∑ v, Real.cos (θ v)) = (Fintype.card V : ℝ)*a) (u : V) :
    (∑ v ∈ Gᶜ.neighborFinset u, Real.sin (θ u-θ v)) =
      (Fintype.card V : ℝ)*a*Real.sin (θ u) := by
  have hpoint (v : V) :
      (if Gᶜ.Adj u v then Real.sin (θ u-θ v) else 0) =
        Real.sin (θ u-θ v) - (if G.Adj u v then Real.sin (θ u-θ v) else 0) := by
    by_cases heq : u = v
    · subst v
      simp
    · by_cases hadj : G.Adj u v <;> simp [SimpleGraph.compl_adj, heq, hadj]
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  have heq : (∑ v, if G.Adj u v then Real.sin (θ u-θ v) else 0) = 0 := by
    have hneg : (∑ v, if G.Adj u v then Real.sin (θ u-θ v) else 0) =
        -(∑ v, if G.Adj u v then Real.sin (θ v-θ u) else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hadj : G.Adj u v <;> simp [hadj, Real.sin_sub] <;> ring
    rw [hneg, localMin_equilibrium h u, neg_zero]
  rw [heq, sub_zero]
  simp_rw [Real.sin_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsin, hcos]
  ring

theorem missingCosSum_row_bound {G : SimpleGraph V} {θ : V → ℝ} {a D : ℝ}
    (h : IsLocalMin (energy G) θ)
    (hsin : (∑ v, Real.sin (θ v)) = 0)
    (hcos : (∑ v, Real.cos (θ v)) = (Fintype.card V : ℝ)*a)
    (hdegree : ∀ u, (Gᶜ.degree u : ℝ) ≤ D) (u : V) :
    (missingCosSum G θ u)^2 +
      ((Fintype.card V : ℝ)*a*Real.sin (θ u))^2 ≤ D^2 := by
  have hrow := sum_abs_cos_sq_add_sum_sin_sq_le_card_sq (Gᶜ.neighborFinset u)
    (fun v => θ u-θ v)
  rw [missing_sine_sum h hsin hcos u] at hrow
  change (missingCosSum G θ u)^2 +
    ((Fintype.card V : ℝ)*a*Real.sin (θ u))^2 ≤ (Gᶜ.degree u : ℝ)^2 at hrow
  exact hrow.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdegree u) 2)

theorem sum_sin_sq (θ : V → ℝ) :
    (∑ u, Real.sin (θ u)^2) =
      ((Fintype.card V : ℝ) - ∑ u, Real.cos (2*θ u))/2 := by
  have hpoint (u : V) : Real.sin (θ u)^2 = (1-Real.cos (2*θ u))/2 := by
    nlinarith [Real.cos_two_mul (θ u), Real.sin_sq_add_cos_sq (θ u)]
  simp_rw [hpoint, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp

theorem second_moment_sine_bound {θ : V → ℝ} {b : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hb : 0 ≤ b)
    (hsecond : momentSquare θ 2 = (Fintype.card V : ℝ)^2*b^2) :
    (Fintype.card V : ℝ)*(1-b)/2 ≤ ∑ u, Real.sin (θ u)^2 := by
  have hcos : (∑ u, Real.cos (2*θ u)) ≤ (Fintype.card V : ℝ)*b := by
    have hm := hsecond
    unfold momentSquare at hm
    have hnb : 0 ≤ (Fintype.card V : ℝ)*b := mul_nonneg hn.le hb
    nlinarith [sq_nonneg (∑ u, Real.sin (2*θ u))]
  rw [sum_sin_sq]
  nlinarith

theorem missingCosSum_global_bound {G : SimpleGraph V} {θ : V → ℝ} {a b p : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hb : 0 ≤ b)
    (h : IsLocalMin (energy G) θ)
    (hsin : (∑ v, Real.sin (θ v)) = 0)
    (hcos : (∑ v, Real.cos (θ v)) = (Fintype.card V : ℝ)*a)
    (hsecond : momentSquare θ 2 = (Fintype.card V : ℝ)^2*b^2)
    (hdegree : ∀ u, (Gᶜ.degree u : ℝ) ≤ (Fintype.card V : ℝ)*(1-p)) :
    (∑ u, missingCosSum G θ u)^2 ≤
      (Fintype.card V : ℝ)^4 * ((1-p)^2-a^2*(1-b)/2) := by
  let n : ℝ := Fintype.card V
  let S : ℝ := ∑ u, Real.sin (θ u)^2
  have hrows := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => missingCosSum_row_bound h hsin hcos hdegree u)
  have hrows' : (∑ u, (missingCosSum G θ u)^2) + n^2*a^2*S ≤ n*(n*(1-p))^2 := by
    simpa only [n, S, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hrows
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : V => (1 : ℝ))
    (missingCosSum G θ)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have htimes := mul_le_mul_of_nonneg_left hrows' hn.le
  have hsinbound : n*(1-b)/2 ≤ S := second_moment_sine_bound hn hb hsecond
  have hprod := mul_le_mul_of_nonneg_left hsinbound
    (mul_nonneg (pow_nonneg hn.le 3) (sq_nonneg a))
  change (∑ u, missingCosSum G θ u)^2 ≤ n^4*((1-p)^2-a^2*(1-b)/2)
  change (∑ u, missingCosSum G θ u)^2 ≤ n*(∑ u, (missingCosSum G θ u)^2) at hcs
  change n*((∑ u, (missingCosSum G θ u)^2)+n^2*a^2*S) ≤ n*(n*(n*(1-p))^2) at htimes
  nlinarith only [hcs, htimes, hprod]

theorem cosineDefect_lower_bound (x : ℝ) : -2*|Real.cos x| ≤ cosineDefect x := by
  have hc := Real.abs_cos_le_one x
  have hsq : (Real.cos x)^2 ≤ |Real.cos x| := by
    have hh := mul_nonneg (abs_nonneg (Real.cos x)) (sub_nonneg.mpr hc)
    nlinarith [sq_abs (Real.cos x)]
  unfold cosineDefect
  linarith [neg_abs_le (Real.cos x)]

theorem sum_missing_cosineDefect_eq (G : SimpleGraph V) (θ : V → ℝ) :
    (∑ u, ∑ v ∈ Gᶜ.neighborFinset u, cosineDefect (θ u-θ v)) =
      ∑ u, ∑ v, if G.Adj u v then 0 else cosineDefect (θ u-θ v) := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases heq : u = v
  · subst v
    simp [cosineDefect]
  · by_cases hadj : G.Adj u v <;> simp [SimpleGraph.compl_adj, heq, hadj]

theorem complement_cosineDefect_lower_bound (G : SimpleGraph V) (θ : V → ℝ) :
    -2*(∑ u, missingCosSum G θ u) ≤
      ∑ u, ∑ v, if G.Adj u v then 0 else cosineDefect (θ u-θ v) := by
  rw [← sum_missing_cosineDefect_eq]
  simp only [missingCosSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  exact cosineDefect_lower_bound _

/-- Source Proposition 1 with the rotation and degree normalization made explicit.
The proposition is derived from actual local minimality, with no graph inequality
assumed.  The remaining rotation wrapper must supply the displayed moment data. -/
theorem order_parameter_proposition_rotated {G : SimpleGraph V} {θ : V → ℝ} {a b p : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hb : 0 ≤ b)
    (h : IsLocalMin (energy G) θ)
    (hsin : (∑ v, Real.sin (θ v)) = 0)
    (hcos : (∑ v, Real.cos (θ v)) = (Fintype.card V : ℝ)*a)
    (hsecond : momentSquare θ 2 = (Fintype.card V : ℝ)^2*b^2)
    (hdegree : ∀ u, (Gᶜ.degree u : ℝ) ≤ (Fintype.card V : ℝ)*(1-p)) :
    0 ≤ 16*(1-p)^2-8*a^2*(1-b) ∧
      1-2*a^2+b^2 ≤ Real.sqrt (16*(1-p)^2-8*a^2*(1-b)) := by
  let n : ℝ := Fintype.card V
  let A : ℝ := ∑ u, missingCosSum G θ u
  have hn2 : 0 < n^2 := sq_pos_of_pos hn
  have hm1 : momentSquare θ 1 = n^2*a^2 := by
    simp only [momentSquare, one_mul, hsin, hcos]
    dsimp [n]
    ring
  have hupper := localMin_complement_cosineDefect_le h
  rw [hm1, hsecond] at hupper
  have hlower := complement_cosineDefect_lower_bound G θ
  have hL : 1-2*a^2+b^2 ≤ 4*A/n^2 := by
    apply (le_div_iff₀ hn2).2
    change -2*A ≤ _ at hlower
    change _ ≤ n^2*a^2-(n^2+n^2*b^2)/2 at hupper
    nlinarith only [hlower, hupper]
  have hglobal := missingCosSum_global_bound hn hb h hsin hcos hsecond hdegree
  change A^2 ≤ n^4*((1-p)^2-a^2*(1-b)/2) at hglobal
  have hsq : (4*A/n^2)^2 ≤ 16*(1-p)^2-8*a^2*(1-b) := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hn2)).2
    nlinarith only [hglobal]
  exact ⟨(sq_nonneg _).trans hsq, hL.trans (Real.le_sqrt_of_sq_le hsq)⟩

theorem complement_degree_le_of_internal_connectivity (G : SimpleGraph V) {p : ℝ}
    (hn : 0 < (Fintype.card V : ℝ))
    (hp : p ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) (u : V) :
    (Gᶜ.degree u : ℝ) ≤ (Fintype.card V : ℝ)*(1-p) := by
  have hnp : p*(Fintype.card V : ℝ) ≤ (G.minDegree : ℝ)+1 :=
    (le_div_iff₀ hn).mp hp
  have hmin : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := by
    exact_mod_cast G.minDegree_le_degree u
  have hn1 : 1 ≤ Fintype.card V := Nat.succ_le_iff.mpr (by exact_mod_cast hn)
  have hdeg : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  rw [G.degree_compl, Nat.cast_sub hdeg, Nat.cast_sub hn1, Nat.cast_one]
  nlinarith only [hnp, hmin]

/-- The rotated form with the manuscript's internal minimum-degree convention. -/
theorem order_parameter_proposition_of_internal_connectivity
    {G : SimpleGraph V} {θ : V → ℝ} {a b p : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (hb : 0 ≤ b)
    (h : IsLocalMin (energy G) θ)
    (hsin : (∑ v, Real.sin (θ v)) = 0)
    (hcos : (∑ v, Real.cos (θ v)) = (Fintype.card V : ℝ)*a)
    (hsecond : momentSquare θ 2 = (Fintype.card V : ℝ)^2*b^2)
    (hp : p ≤ ((G.minDegree : ℝ)+1)/(Fintype.card V : ℝ)) :
    0 ≤ 16*(1-p)^2-8*a^2*(1-b) ∧
      1-2*a^2+b^2 ≤ Real.sqrt (16*(1-p)^2-8*a^2*(1-b)) :=
  order_parameter_proposition_rotated hn hb h hsin hcos hsecond
    (complement_degree_le_of_internal_connectivity G hn hp)

end Kuramoto
