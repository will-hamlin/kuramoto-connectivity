import Kuramoto.Basic
import Mathlib.Combinatorics.SimpleGraph.Path

open scoped Classical

namespace Kuramoto

variable {V : Type*} [Fintype V]

/-- The finite-size connectivity assertion used by the order-parameter argument.
Closed neighborhoods of any two vertices overlap. -/
theorem connected_of_card_lt_twice_minDegree_add_one (G : SimpleGraph V) [Nonempty V]
    (hd : Fintype.card V < 2 * (G.minDegree + 1)) : G.Connected := by
  classical
  refine ⟨?_⟩
  intro u v
  let A := insert u (G.neighborFinset u)
  let B := insert v (G.neighborFinset v)
  have hA : A.card = G.degree u + 1 := by
    simp [A, G.not_mem_neighborFinset_self]
  have hB : B.card = G.degree v + 1 := by
    simp [B, G.not_mem_neighborFinset_self]
  have hcard : (Finset.univ : Finset V).card < A.card + B.card := by
    rw [Finset.card_univ, hA, hB]
    have hu := G.minDegree_le_degree u
    have hv := G.minDegree_le_degree v
    omega
  obtain ⟨w, hw⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ A) (Finset.subset_univ B) hcard
  obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
  have huw : G.Reachable u w := by
    rcases Finset.mem_insert.mp hwA with hw | hw
    · subst w
      exact SimpleGraph.Reachable.rfl
    · exact (G.mem_neighborFinset u w |>.mp hw).reachable
  have hvw : G.Reachable v w := by
    rcases Finset.mem_insert.mp hwB with hw | hw
    · subst w
      exact SimpleGraph.Reachable.rfl
    · exact (G.mem_neighborFinset v w |>.mp hw).reachable
  exact huw.trans hvw.symm

end Kuramoto
