import Kuramoto.BulkPointwise
import Kuramoto.BulkAlgebra

namespace Kuramoto
open scoped BigOperators

def OppQuarter (j k : Fin 4) : Prop := j ≠ k ∧ ¬NextQuarter j k ∧ ¬NextQuarter k j
instance (j k : Fin 4) : Decidable (OppQuarter j k) := inferInstanceAs
  (Decidable (j ≠ k ∧ ¬NextQuarter j k ∧ ¬NextQuarter k j))

noncomputable def pairSum {V : Type*} (B : Finset V) (f : V → V → ℝ) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ B, f u v
noncomputable def sameSum {V : Type*} (B : Finset V) (label : V → Fin 4)
    (f : V → V → ℝ) : ℝ := pairSum B (fun u v => if label u=label v then f u v else 0)
noncomputable def nextSum {V : Type*} (B : Finset V) (label : V → Fin 4)
    (f : V → V → ℝ) : ℝ := pairSum B (fun u v => if NextQuarter (label u) (label v) then f u v else 0)
noncomputable def oppSum {V : Type*} (B : Finset V) (label : V → Fin 4)
    (f : V → V → ℝ) : ℝ := pairSum B (fun u v => if OppQuarter (label u) (label v) then f u v else 0)

theorem pairSum_swap {V : Type*} (B : Finset V) (f : V → V → ℝ) :
    pairSum B (fun u v => f v u) = pairSum B f := Finset.sum_comm

theorem pairSum_add {V : Type*} (B : Finset V) (f g : V → V → ℝ) :
    pairSum B (fun u v => f u v+g u v) = pairSum B f+pairSum B g := by
  simp [pairSum,Finset.sum_add_distrib]

theorem pairSum_congr {V : Type*} (B : Finset V) {f g : V → V → ℝ}
    (h : ∀ u ∈ B, ∀ v ∈ B, f u v = g u v) : pairSum B f = pairSum B g := by
  apply Finset.sum_congr rfl
  intro u hu
  exact Finset.sum_congr rfl (fun v hv => h u hu v hv)

/-- One adjacent orientation is doubled, whereas opposite pairs stay ordered. -/
theorem pairSum_partition {V : Type*} (B : Finset V) (label : V → Fin 4)
    (f : V → V → ℝ) (hf : ∀ u ∈ B, ∀ v ∈ B, f u v = f v u) :
    pairSum B f = sameSum B label f+2*nextSum B label f+oppSum B label f := by
  have hp (j k : Fin 4) (z : ℝ) : z =
      (if j=k then z else 0)+(if NextQuarter j k then z else 0)+
      (if NextQuarter k j then z else 0)+(if OppQuarter j k then z else 0) := by
    fin_cases j <;> fin_cases k <;> simp [NextQuarter,OppQuarter,Fin.reduceFinMk]
  have hh := pairSum_congr B (fun u _ v _ => hp (label u) (label v) (f u v))
  simp only [pairSum_add] at hh
  have hrev : pairSum B (fun u v => if NextQuarter (label v) (label u) then f u v else 0) =
      nextSum B label f := by
    rw [← pairSum_swap B (fun u v => if NextQuarter (label v) (label u) then f u v else 0)]
    apply pairSum_congr
    intro u hu v hv
    simp only [hf u hu v hv]
  rw [hrev] at hh
  change pairSum B f = sameSum B label f+nextSum B label f+nextSum B label f+oppSum B label f at hh
  linarith

theorem pairSum_nonneg {V : Type*} (B : Finset V) {f : V → V → ℝ}
    (hf : ∀ u ∈ B, ∀ v ∈ B, 0 ≤ f u v) : 0 ≤ pairSum B f :=
  Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv => hf u hu v hv

theorem sameSum_nonneg {V : Type*} (B : Finset V) (label : V → Fin 4)
    {f : V → V → ℝ} (hf : ∀ u ∈ B, ∀ v ∈ B, 0 ≤ f u v) :
    0 ≤ sameSum B label f := by
  apply pairSum_nonneg
  intro u hu v hv
  split
  · exact hf u hu v hv
  · exact le_rfl

theorem nextSum_nonneg {V : Type*} (B : Finset V) (label : V → Fin 4)
    {f : V → V → ℝ} (hf : ∀ u ∈ B, ∀ v ∈ B, 0 ≤ f u v) :
    0 ≤ nextSum B label f := by
  apply pairSum_nonneg
  intro u hu v hv
  split
  · exact hf u hu v hv
  · exact le_rfl

theorem oppSum_nonneg {V : Type*} (B : Finset V) (label : V → Fin 4)
    {f : V → V → ℝ} (hf : ∀ u ∈ B, ∀ v ∈ B, 0 ≤ f u v) :
    0 ≤ oppSum B label f := by
  apply pairSum_nonneg
  intro u hu v hv
  split
  · exact hf u hu v hv
  · exact le_rfl

end Kuramoto
