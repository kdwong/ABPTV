import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairProjection
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Normalized induction when the parabolic is the whole group -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g E Ω : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] {P : HarishChandraPair K g}
  {τ : Representation ℂ K E}

namespace Parabolic

/-- The half trace vanishes for the identity Levi projection.

Blueprint: harish_chandra.identity_induction
-/
theorem halfTrace_identity (X : g) : halfTrace (LieHom.id : g →ₗ⁅ℂ⁆ g) X = 0 := by
  let r : g →ₗ⁅ℂ⁆ g := LieHom.id
  have hz : LieModule.toEnd ℂ g r.ker X = 0 := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LieModule.toEnd ℂ g r.ker X v).property
  change (1 / 2 : ℂ) • LinearMap.trace ℂ r.ker (LieModule.toEnd ℂ g r.ker X) = 0
  rw [hz,map_zero,smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the identity realizes induction on the twisted inducing space.

Blueprint: harish_chandra.identity_induction
-/
theorem identity_compact_family {d : g →ₗ⁅ℂ⁆ End ℂ E} (h : IsGKModule P τ d)
    (ν : Ω → LieCharacter ℂ g) (hν : ∀ z k X, ν z (P.adjoint k X) = ν z X)
    (hν₀ : ∀ z Y, ν z (P.embedding Y) = 0) :
    IsCompactFamily (i := MonoidHom.id K) (ρ := τ) P LieHom.id LieHom.id ν (fun _ ↦ d)
      (fun z ↦ centralAction LieHom.id (ν z) d) (IntertwiningMap.id τ) := by
  have hi : IsPairProjection P P LieHom.id :=
    ⟨fun X ↦ ⟨X,rfl⟩,rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  refine ⟨fun z ↦ hi.compatible h _ (hν z) (hν₀ z),?_,?_,?_⟩
  · intro z X v
    change d X v + ν z X • v = d X v + (ν z X + halfTrace LieHom.id X) • v
    rw [halfTrace_identity,add_zero]
  · intro v hv
    have he : τ 1 v = 0 := hv 1
    simpa using he
  · intro f hf
    refine ⟨f 1,fun k ↦ ?_⟩
    have he : f (k * 1) = τ k (f 1) := hf.equivariant k 1
    rw [mul_one] at he
    exact he.symm

end Parabolic

end Langlands.HarishChandra
