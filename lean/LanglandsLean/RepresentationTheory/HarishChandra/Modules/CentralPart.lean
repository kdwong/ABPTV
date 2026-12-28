import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralSplitting

/-! # The scalar character along a central summand -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g g₁ : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : HarishChandraPair K g₁} {P : HarishChandraPair K g}
  {r : g₁ →ₗ⁅ℂ⁆ g} {j : g →ₗ⁅ℂ⁆ g₁}

namespace IsCentralSplitting
variable (h : IsCentralSplitting P₁ P r j)
include h

/-- The central part belongs to the kernel.

Blueprint: harish_chandra.central_part
-/
theorem part_kernel (X) : r (centralPart r j X) = 0 := by
  change r (X - j (r X)) = 0
  rw [map_sub,h.right,sub_self]

/-- The central part vanishes on the section.

Blueprint: harish_chandra.central_part
-/
theorem part_section (X) : centralPart r j (j X) = 0 := by
  change j X - j (r (j X)) = 0
  rw [h.right,sub_self]

/-- Projection to the kernel is idempotent.

Blueprint: harish_chandra.central_part
-/
theorem part_idem (X) : centralPart r j (centralPart r j X) = centralPart r j X := by
  change centralPart r j X - j (r (centralPart r j X)) = _
  rw [h.part_kernel,map_zero,sub_zero]

/-- The projection is unchanged under the whole compact group.

Blueprint: harish_chandra.central_part
-/
theorem part_adjoint (k X) : centralPart r j (P₁.adjoint k X) = centralPart r j X := by
  have hh := h.fixed _ (h.part_kernel X) k
  change P₁.adjoint k (X - j (r X)) = _ at hh
  change P₁.adjoint k X - j (r (P₁.adjoint k X)) = _
  rw [map_sub,h.equivariant] at hh
  rw [h.adjoint,hh]

/-- The compact embedding lies in the section.

Blueprint: harish_chandra.central_part
-/
theorem part_compact (Y) : centralPart r j (P₁.embedding Y) = 0 :=
  sub_eq_zero.mpr (h.preserves Y).symm

/-- All brackets lie in the section.

Blueprint: harish_chandra.central_part
-/
theorem part_bracket (X Y : g₁) : centralPart r j ⁅X,Y⁆ = 0 := by
  have he (U V : g₁) : ⁅U,V⁆ = ⁅j (r U),V⁆ := by
    have ht : ⁅U - j (r U),V⁆ = 0 := h.central _ (h.part_kernel U) V
    rwa [sub_lie,sub_eq_zero] at ht
  change ⁅X,Y⁆ - j (r ⁅X,Y⁆) = 0
  rw [r.map_lie,j.map_lie,sub_eq_zero,he X,← lie_skew,he Y,lie_skew]

/-- An arbitrary linear form restricted to the central factor.

Blueprint: harish_chandra.central_part
-/
theorem character (f : Dual ℂ g₁) :
    ∃ χ : LieCharacter ℂ g₁, (∀ k X, χ (P₁.adjoint k X) = χ X) ∧
      (∀ Y, χ (P₁.embedding Y) = 0) ∧ ∀ X, χ X = f (centralPart r j X) := by
  let χ : LieCharacter ℂ g₁ := ⟨f.comp (centralPart r j), fun {X Y} ↦ by
    change f (centralPart r j ⁅X,Y⁆) = ⁅_,_⁆
    rw [h.part_bracket,map_zero,Ring.lie_def,mul_comm,sub_self]⟩
  refine ⟨χ,fun k X ↦ congrArg f (h.part_adjoint k X),fun Y ↦ ?_,fun _ ↦ rfl⟩
  change f (centralPart r j (P₁.embedding Y)) = 0
  rw [h.part_compact,map_zero]

end IsCentralSplitting

end Langlands.HarishChandra
