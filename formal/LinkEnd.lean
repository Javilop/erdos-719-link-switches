import LinkSchedule
import Decomposition

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

/-- The conclusion of the official decomposition problem, under the
    schedule hypothesis of Theorem 4. No relation between n and r is required. -/
theorem erdos_719_of_schedule {n r : ℕ} {H : Family (Fin n)} (h : H.IsUniform r)
    (q : Schedule r (simplices H r)) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  obtain ⟨P,sub,p,C,cc,hit,ct⟩ := schedule_cover q (fun U u => (simplex.mp u).1)
  obtain ⟨D,hd,dt⟩ := partition_of_packing h sub p
  have := after_cover h cc hit
  exact ⟨D,hd,by omega⟩

end Sauer.Switches
