import LinkTwin
import LinkEnd

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

/-- Problem 719, with only the link schedule assumption inserted. -/
theorem erdos_719_switches :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    Schedule r (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H q h
  exact erdos_719_of_schedule h q

/-- Problem 719, with only the two-face assumption inserted. -/
theorem erdos_719_twin :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∃ M, MaximalSize (simplices H r) M ∧ ∀ U ∈ M, ∃ B D, Twin r (simplices H r) U B D) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r le n H ok h
  obtain ⟨M,m,g⟩ := ok
  have sz : Uniform (r+1) (simplices H r) := fun _ h' => (simplex.mp h').1
  obtain ⟨C,c,hit,cost⟩ := twin_cover sz le m g
  obtain ⟨D,d,x⟩ := partition_of_packing h m.1 m.2.1
  exact ⟨D,d,by have := after_cover h c hit;omega⟩

end Sauer.Switches
