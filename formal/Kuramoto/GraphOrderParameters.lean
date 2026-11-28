import Kuramoto.LocalField
import Kuramoto.Rotation
import Kuramoto.Proposition
import Kuramoto.OrderParameters

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

theorem momentSquare_nonneg (θ : V → ℝ) (k : ℝ) : 0 ≤ momentSquare θ k := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Lemma A for the actual graph energy. All source inequalities, the choice of
phase gauge, and the connectedness hypothesis are discharged inside the proof.
The moments here are unnormalized, so the right side includes `n²`. -/
theorem graph_order_parameter_estimate {G : SimpleGraph V} {θ : V → ℝ} {e : ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (he : 0 ≤ e) (he64 : e ≤ 1 / 64)
    (h : IsLocalMin (energy G) θ) (hns : ¬Synchronized θ)
    (hp : (3 / 4 : ℝ) - e ≤ ((G.minDegree : ℝ) + 1) / (Fintype.card V : ℝ)) :
    2 * momentSquare θ 1 + momentSquare θ 2 ≤
      (33 / 4 : ℝ) * e * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := hn
  have hdeg : (3 / 4 - e) * n ≤ (G.minDegree : ℝ) + 1 :=
    (le_div_iff₀ hn).mp hp
  have hen : e * n ≤ (1 / 64 : ℝ) * n := mul_le_mul_of_nonneg_right he64 hn'.le
  have hcard : Fintype.card V < 2 * (G.minDegree + 1) := by
    have hh : n < 2 * ((G.minDegree : ℝ) + 1) := by nlinarith only [hdeg, hen, hn']
    dsimp [n] at hh
    exact_mod_cast hh
  letI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hn)
  have hc := connected_of_card_lt_twice_minDegree_add_one G hcard
  obtain ⟨c, hsin, hC, hCsq⟩ := exists_first_moment_gauge θ
  let φ : V → ℝ := fun u => θ u - c
  let a : ℝ := (∑ u, Real.cos (φ u)) / n
  let b : ℝ := Real.sqrt (momentSquare θ 2) / n
  have hφ : IsLocalMin (energy G) φ := localMin_sub_const h c
  have hnsφ : ¬Synchronized φ := by
    intro hs
    exact hns ((synchronized_sub_const_iff θ c).mp hs)
  have ha : 0 ≤ a := div_nonneg hC hn'.le
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) hn'.le
  have hcos : (∑ u, Real.cos (φ u)) = n * a := by
    dsimp [a]
    field_simp [hn'.ne']
  have hfirst : momentSquare θ 1 = n ^ 2 * a ^ 2 := by
    change (∑ u, Real.cos (φ u)) ^ 2 = momentSquare θ 1 at hCsq
    rw [hcos] at hCsq
    nlinarith only [hCsq]
  have hsecond : momentSquare φ 2 = n ^ 2 * b ^ 2 := by
    change momentSquare (fun u => θ u - c) 2 = _
    rw [momentSquare_sub_const]
    dsimp [b]
    rw [div_pow, Real.sq_sqrt (momentSquare_nonneg θ 2)]
    field_simp [hn'.ne']
  have hsmall := localMin_cos_sum_le_of_not_synchronized hc hφ hnsφ
  have hae : a ≤ 1 / 4 + e := by
    apply (div_le_iff₀ hn').mpr
    change (∑ u, Real.cos (φ u)) ≤ n - (G.minDegree : ℝ) - 1 at hsmall
    nlinarith only [hsmall, hdeg]
  have hh := order_parameter_proposition_of_internal_connectivity hn hb hφ hsin hcos hsecond hp
  have heq : 1 - ((3 / 4 : ℝ) - e) = 1 / 4 + e := by ring
  rw [heq] at hh
  have hscalar := order_parameter_estimate he he64 ha hae hh.1 hh.2
  have hscaled := mul_le_mul_of_nonneg_right hscalar (sq_nonneg n)
  have hsecond' : momentSquare θ 2 = n ^ 2 * b ^ 2 := by
    simpa only [φ, momentSquare_sub_const] using hsecond
  rw [hfirst, hsecond']
  change 2 * (n ^ 2 * a ^ 2) + n ^ 2 * b ^ 2 ≤ (33 / 4 : ℝ) * e * n ^ 2
  nlinarith only [hscaled]

end Kuramoto
