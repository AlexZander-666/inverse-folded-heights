import FibreTarget

namespace Fold72

theorem verifiedFibre : FibreSpecification := by
  intro n H pos
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := Storage.complete H pos
  obtain ⟨j,k,l,m⟩ := Budget.all_space H
  exact ⟨a,b,(Storage.archiveEquiv H).bijective,c,d,e,f,g,
    Shape.all_partitions H,fun _ _ hx ↦ Shape.no_spurious hx,h,i,j,k,l,m,Budget.BitCost.all_calls H pos⟩

end Fold72
