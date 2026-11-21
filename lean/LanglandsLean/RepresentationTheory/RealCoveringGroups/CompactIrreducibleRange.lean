import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! # An injective intertwiner into an irreducible compact type is surjective -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The range of a nonzero intertwiner into an irreducible representation
is the whole representation. -/
theorem compactIntertwining_surjective_of_injective
    {G X Y : Type*} [Group G] [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [Nontrivial X]
    (ρ : Representation ℂ G X) (σ : Representation ℂ G Y)
    [IsSimpleOrder (Subrepresentation σ)]
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Surjective f := by
  have htop : f.range = ⊤ := by
    rcases eq_bot_or_eq_top f.range with h | h
    · obtain ⟨x, hx⟩ := exists_ne (0 : X)
      have hm : f x ∈ f.range := ⟨x, rfl⟩
      rw [h] at hm
      change f x = 0 at hm
      exact (hx (hf (hm.trans (map_zero f).symm))).elim
    · exact h
  intro y
  have hm : y ∈ f.range := by rw [htop]; trivial
  exact hm

end Langlands.RealCoveringGroups
