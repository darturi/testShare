import Mathlib

namespace Lea.P6a4584b313b8ddc4ba20e377

/-- In a compact topological space, every indexed open cover has a finite subcover. -/
theorem compactness_criterion {α ι : Type*} [TopologicalSpace α] [CompactSpace α]
    (U : ι → Set α) (hU_open : ∀ i, IsOpen (U i)) (hU_cover : ∀ x, ∃ i, x ∈ U i) :
    ∃ s : Finset ι, ∀ x, ∃ i ∈ s, x ∈ U i := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open (by
    intro x hx
    simpa [Set.mem_iUnion] using hU_cover x)
  exact ⟨s, by
    intro x
    have hx : x ∈ ⋃ i ∈ s, U i := by
      simpa using hs (by simp : x ∈ (Set.univ : Set α))
    simpa [Set.mem_iUnion] using hx⟩

end Lea.P6a4584b313b8ddc4ba20e377
