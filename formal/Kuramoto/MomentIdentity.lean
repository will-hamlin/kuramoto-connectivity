import Kuramoto.Calculus

/-!
Finite trigonometric moment identities and the complementary-edge inequality.
All graph claims below start with actual local minimality of the graph energy.
-/

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- The squared magnitude of the unnormalized k-th circular moment. -/
noncomputable def momentSquare (θ : V → ℝ) (k : ℝ) : ℝ :=
  (∑ u, Real.cos (k * θ u))^2 + (∑ u, Real.sin (k * θ u))^2

theorem sum_cos_difference (θ : V → ℝ) :
    (∑ u, ∑ v, Real.cos (θ u - θ v)) =
      (∑ u, Real.cos (θ u))^2 + (∑ u, Real.sin (θ u))^2 := by
  simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, pow_two]

private theorem cos_difference_square (x y : ℝ) :
    Real.cos (x-y)^2 = (1 + Real.cos (2*x-2*y))/2 := by
  rw [show 2*x-2*y = 2*(x-y) by ring, Real.cos_two_mul]
  ring

theorem sum_cos_difference_square (θ : V → ℝ) :
    (∑ u, ∑ v, Real.cos (θ u - θ v)^2) =
      ((Fintype.card V : ℝ)^2 + momentSquare θ 2)/2 := by
  simp_rw [cos_difference_square, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [sum_cos_difference (fun u => 2*θ u)]
  simp [momentSquare, pow_two]

/-- C is the function cos minus cos squared used in the source estimate. -/
noncomputable def cosineDefect (x : ℝ) : ℝ := Real.cos x - Real.cos x^2

theorem sum_cosineDefect (θ : V → ℝ) :
    (∑ u, ∑ v, cosineDefect (θ u-θ v)) =
      momentSquare θ 1 - ((Fintype.card V : ℝ)^2+momentSquare θ 2)/2 := by
  simp_rw [cosineDefect, Finset.sum_sub_distrib]
  rw [sum_cos_difference, sum_cos_difference_square]
  simp [momentSquare]

theorem chord_square (x y : ℝ) :
    (Real.cos x-Real.cos y)^2 + (Real.sin x-Real.sin y)^2 =
      2-2*Real.cos (x-y) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

theorem quadraticForm_moment_identity (G : SimpleGraph V) (θ : V → ℝ) :
    quadraticForm G θ (fun u => Real.cos (θ u)) +
      quadraticForm G θ (fun u => Real.sin (θ u)) =
        2 * ∑ u, ∑ v, if G.Adj u v then cosineDefect (θ u-θ v) else 0 := by
  classical
  simp only [quadraticForm, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hadj : G.Adj u v
  · simp only [hadj, if_true]
    rw [← mul_add, chord_square]
    simp only [cosineDefect]
    ring
  · simp [hadj]

theorem localMin_edge_cosineDefect_nonneg {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) :
    0 ≤ ∑ u, ∑ v, if G.Adj u v then cosineDefect (θ u-θ v) else 0 := by
  classical
  have hc := localMin_quadraticForm_nonneg h (fun u => Real.cos (θ u))
  have hs := localMin_quadraticForm_nonneg h (fun u => Real.sin (θ u))
  have hid := quadraticForm_moment_identity G θ
  linarith

/-- The source Lemma 1, expressed using unnormalized moments and ordered pairs.
Diagonal terms vanish since cosineDefect 0 = 0, so adding bookkeeping self-loops
does not change this statement. -/
theorem localMin_complement_cosineDefect_le {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) :
    (∑ u, ∑ v, if G.Adj u v then 0 else cosineDefect (θ u-θ v)) ≤
      momentSquare θ 1 - ((Fintype.card V : ℝ)^2+momentSquare θ 2)/2 := by
  classical
  have hsplit :
      (∑ u, ∑ v, if G.Adj u v then cosineDefect (θ u-θ v) else 0) +
      (∑ u, ∑ v, if G.Adj u v then 0 else cosineDefect (θ u-θ v)) =
      ∑ u, ∑ v, cosineDefect (θ u-θ v) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hadj : G.Adj u v <;> simp [hadj]
  rw [sum_cosineDefect] at hsplit
  have hn := localMin_edge_cosineDefect_nonneg h
  linarith

/-- The same inequality in the normalized moment coordinates of the manuscript. -/
theorem localMin_complement_cosineDefect_le_normalized
    {G : SimpleGraph V} {θ : V → ℝ}
    (hn : 0 < (Fintype.card V : ℝ)) (h : IsLocalMin (energy G) θ) :
    (∑ u, ∑ v, if G.Adj u v then 0 else cosineDefect (θ u-θ v)) ≤
      (Fintype.card V : ℝ)^2 / 2 *
        (-1 + 2*(momentSquare θ 1 / (Fintype.card V : ℝ)^2) -
          momentSquare θ 2 / (Fintype.card V : ℝ)^2) := by
  have hid : (Fintype.card V : ℝ)^2 / 2 *
        (-1 + 2*(momentSquare θ 1 / (Fintype.card V : ℝ)^2) -
          momentSquare θ 2 / (Fintype.card V : ℝ)^2) =
      momentSquare θ 1 - ((Fintype.card V : ℝ)^2+momentSquare θ 2)/2 := by
    field_simp [ne_of_gt hn]
    <;> ring
  rw [hid]
  exact localMin_complement_cosineDefect_le h

end Kuramoto
