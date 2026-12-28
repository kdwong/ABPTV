import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StandardRankOneMultiplicityFamily

/-! # The compact multiplicity on the intersection with the inducing subgroup -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (A K : Subgroup G) (ρ : Representation ℂ K V)

set_option backward.isDefEq.respectTransparency false in
/-- The two literal subgroup descriptions of the original spherical
multiplicity identify the same complex linear functionals. -/
def compactMultiplicitySubgroupOfEquiv :
    CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ ≃ₗ[ℂ]
      Representation.IntertwiningMap (ρ.comp (A.subgroupOf K).subtype)
        (Representation.trivial ℂ (A.subgroupOf K) ℂ) where
  toFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' m := by
        ext v
        let x : ↥(A ⊓ K) := ⟨m.1.1, m.property, m.1.property⟩
        exact DFunLike.congr_fun (f.isIntertwining' x) v }
  invFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' m := by
        ext v
        let x : A.subgroupOf K := ⟨⟨m.1, m.property.2⟩, m.property.1⟩
        exact DFunLike.congr_fun (f.isIntertwining' x) v }
  left_inv f := IntertwiningMap.ext rfl
  right_inv f := IntertwiningMap.ext rfl
  map_add' f g := IntertwiningMap.ext rfl
  map_smul' c f := IntertwiningMap.ext rfl

end Langlands.RealCoveringGroups
