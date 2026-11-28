import Kuramoto.Calculus

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

noncomputable def complexQuadraticForm (G : SimpleGraph V) (θ : V → ℝ) (F : V → ℂ) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v then Real.cos (θ u - θ v) * ‖F u - F v‖ ^ 2 else 0

theorem complexQuadraticForm_eq_re_add_im (G : SimpleGraph V) (θ : V → ℝ) (F : V → ℂ) :
    complexQuadraticForm G θ F = quadraticForm G θ (fun u => (F u).re) +
      quadraticForm G θ (fun u => (F u).im) := by
  simp only [complexQuadraticForm, quadraticForm]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj u v
  · simp only [h, if_true, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  · simp [h]

/-- The complex-valued test inequality used throughout the analytic proof. -/
theorem localMin_complexQuadraticForm_nonneg {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (F : V → ℂ) : 0 ≤ complexQuadraticForm G θ F := by
  rw [complexQuadraticForm_eq_re_add_im]
  exact add_nonneg (localMin_quadraticForm_nonneg h _) (localMin_quadraticForm_nonneg h _)

theorem quadraticForm_single (G : SimpleGraph V) (θ : V → ℝ) (i : V) :
    quadraticForm G θ (fun u => if u = i then 1 else 0) =
      2 * ∑ v, if G.Adj i v then Real.cos (θ i - θ v) else 0 := by
  have he (u v : V) :
      (if G.Adj u v then Real.cos (θ u - θ v) *
        ((if u = i then 1 else 0) - (if v = i then 1 else 0)) ^ 2 else 0) =
      (if u = i then (if G.Adj u v then Real.cos (θ u - θ v) else 0) else 0) +
      (if v = i then (if G.Adj u v then Real.cos (θ u - θ v) else 0) else 0) := by
    by_cases hu : u = i <;> by_cases hv : v = i
    · subst u
      subst v
      simp
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  simp only [quadraticForm]
  simp_rw [he, Finset.sum_add_distrib]
  have hfirst : (∑ u, ∑ v, if u = i then
      (if G.Adj u v then Real.cos (θ u - θ v) else 0) else 0) =
      ∑ v, if G.Adj i v then Real.cos (θ i - θ v) else 0 := by
    rw [Finset.sum_comm]
    simp
  have hsecond : (∑ u, ∑ v, if v = i then
      (if G.Adj u v then Real.cos (θ u - θ v) else 0) else 0) =
      ∑ v, if G.Adj i v then Real.cos (θ i - θ v) else 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : G.Adj i v
    · have h' : G.Adj v i := G.symm h
      simp only [h, h', if_true]
      rw [show θ v - θ i = -(θ i - θ v) by ring, Real.cos_neg]
    · have h' : ¬G.Adj v i := fun hv => h (G.symm hv)
      simp [h, h']
  rw [hfirst, hsecond]
  ring

/-- Diagonal stability in the original loop-free graph. -/
theorem localMin_neighbor_cos_nonneg {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (i : V) :
    0 ≤ ∑ v, if G.Adj i v then Real.cos (θ i - θ v) else 0 := by
  have hh := localMin_quadraticForm_nonneg h (fun u => if u = i then 1 else 0)
  rw [quadraticForm_single] at hh
  linarith

/-- Adding one bookkeeping self-loop gives the strictly positive local field bound. -/
theorem localMin_looped_localField_ge_one {G : SimpleGraph V} {θ : V → ℝ}
    (h : IsLocalMin (energy G) θ) (i : V) :
    1 ≤ 1 + ∑ v, if G.Adj i v then Real.cos (θ i - θ v) else 0 := by
  linarith [localMin_neighbor_cos_nonneg h i]

end Kuramoto
