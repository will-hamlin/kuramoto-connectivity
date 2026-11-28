import Kuramoto.Calculus

open scoped BigOperators Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- Unit bookkeeping loops; off-diagonal weights are the simple graph's adjacency. -/
noncomputable def loopWeight (G : SimpleGraph V) (u v : V) : ℝ :=
  if u = v ∨ G.Adj u v then 1 else 0

@[simp] theorem loopWeight_self (G : SimpleGraph V) (u : V) : loopWeight G u u = 1 := by
  simp [loopWeight]

theorem loopWeight_symm (G : SimpleGraph V) (u v : V) : loopWeight G u v = loopWeight G v u := by
  simp [loopWeight, eq_comm, G.adj_comm]

theorem loopWeight_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ loopWeight G u v := by
  unfold loopWeight
  split <;> norm_num

theorem loopWeight_le_one (G : SimpleGraph V) (u v : V) : loopWeight G u v ≤ 1 := by
  unfold loopWeight
  split <;> norm_num

theorem loopWeight_mul_sin (G : SimpleGraph V) (θ : V → ℝ) (u v : V) :
    loopWeight G u v * Real.sin (θ u - θ v) =
      if G.Adj u v then Real.sin (θ u - θ v) else 0 := by
  by_cases heq : u = v
  · subst v
    simp
  · by_cases hadj : G.Adj u v <;> simp [loopWeight, heq, hadj]

theorem one_sub_loopWeight (G : SimpleGraph V) (u v : V) :
    1 - loopWeight G u v = if Gᶜ.Adj u v then 1 else 0 := by
  by_cases heq : u = v
  · subst v
    simp
  · by_cases hadj : G.Adj u v <;> simp [loopWeight, SimpleGraph.compl_adj, heq, hadj]

theorem sum_one_sub_loopWeight (G : SimpleGraph V) (u : V) :
    (∑ v, (1 - loopWeight G u v)) = (Gᶜ.degree u : ℝ) := by
  simp only [one_sub_loopWeight]
  rw [← Finset.sum_filter]
  simp only [← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]

end Kuramoto
