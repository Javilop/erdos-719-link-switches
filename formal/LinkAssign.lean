import LinkPhase
import LinkFraction

set_option autoImplicit false
open Finset
namespace Sauer.Switches
variable {α : Type*} [DecidableEq α]

variable {k : ℕ} {F P Q : Family α} {b : Finset α → Finset α} {T U V W : Finset α}

/-- The selected face is shared with at most Y. A loose row may use itself. -/
def Gate (k : ℕ) (F : Family α) (U Y B : Finset α) : Prop :=
  B ∈ U.powersetCard k ∧ B ⊆ Y ∧ ∀ T ∈ F, B ⊆ T → T = U ∨ T = Y

theorem Gate.touch (sz : Uniform (k+1) F) (u : U ∈ F) (v : V ∈ F)
    {A : Finset α} (g : Gate k F U V A) : Touch U V := by
  obtain ⟨inc,eq⟩ := mem_powersetCard.mp g.1
  exact touching_face ((sz U u).trans (sz V v).symm)
    (by rw [eq,sz U u]) inc g.2.1

theorem assign (sz : Uniform (k+1) F) (i : P ⊆ F) (p : Packed P)
    (f : P → Finset α) (inj : Function.Injective f)
    (sup : ∀ U : P, f U ∈ F ∧ ∃ A, Gate k F U (f U) A) :
    ∃ b, Marking k F P b := by
  classical
  choose a ha using fun U : P => (sup U).2
  let c (U : Finset α) := if h : U ∈ P then a ⟨U,h⟩ else ∅
  have g : ∀ U, ∀ u : U ∈ P, Gate k F U (f ⟨U,u⟩) (c U) := by
    intro U u
    simpa [c,u] using ha ⟨U,u⟩
  refine ⟨c,fun U u => (g U u).1,?_,?_⟩
  · intro U u
    have sub : (F.filter fun T => c U ⊆ T) ⊆ {U,f ⟨U,u⟩} := by
      intro T m
      obtain ⟨t,s⟩ := mem_filter.mp m
      simpa only [mem_insert,mem_singleton] using (g U u).2.2 T t s
    exact (card_le_card sub).trans (by
      have := card_insert_le U ({f ⟨U,u⟩} : Family α)
      simpa using this)
  · intro U u V v T t e r
    have gu := g U u
    have gv := g V v
    rcases gu.2.2 T t e with tu|tu <;> rcases gv.2.2 T t r with tv|tv
    · exact tu.symm.trans tv
    · have h := Gate.touch sz (i v) (sup ⟨V,v⟩).1 gv
      rw [← tv,tu] at h
      exact p U u V v h.symm
    · have h := Gate.touch sz (i u) (sup ⟨U,u⟩).1 gu
      rw [← tu,tv] at h
      exact p U u V v h
    · exact congrArg Subtype.val (inj (tu.symm.trans tv))

theorem Marking.restrict (h : Marking k F P b) (s : Q ⊆ F) :
    Marking k Q P b := by
  refine ⟨h.face,?_,fun U u V v T t => h.separate U u V v T (s t)⟩
  intro U u
  exact le_trans (card_le_card (filter_subset_filter _ s)) (h.degree U u)

end Sauer.Switches
