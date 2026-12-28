import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding

/-! # Conjugation on the coordinate ring and on compact tangent vectors -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (P : HarishChandraPair K g) (k : K)

/-- Conjugation has a surjective pullback on the algebraic compact group.

Blueprint: harish_chandra.inner_coordinates
-/
theorem conjugation_coordinates :
    ∃ c : P.group.Coord →ₐ[ℂ] P.group.Coord, Function.Surjective c ∧
      ∀ x f, P.group.point x (c f) = P.group.point (k * x * k⁻¹) f := by
  obtain ⟨_,h,_⟩ := P.equivariant k 0
  choose b hb _ using h
  let c : P.group.Coord →ₐ[ℂ] P.group.Coord :=
    { toFun := b
      map_zero' := P.group.separates fun x ↦ by rw [hb,map_zero,map_zero]
      map_one' := P.group.separates fun x ↦ by rw [hb,map_one,map_one]
      map_add' := fun f g ↦ P.group.separates fun x ↦ by rw [hb,map_add,map_add,hb,hb]
      map_mul' := fun f g ↦ P.group.separates fun x ↦ by rw [hb,map_mul (P.group.point _),map_mul (P.group.point x),hb,hb]
      commutes' := fun z ↦ P.group.separates fun x ↦ by rw [hb,AlgHom.commutes,AlgHom.commutes] }
  refine ⟨c,fun f ↦ ?_,fun x f ↦ hb f x⟩
  obtain ⟨_,h',_⟩ := P.equivariant k⁻¹ 0
  obtain ⟨a,ha,_⟩ := h' f
  refine ⟨a,P.group.separates fun x ↦ ?_⟩
  change P.group.point x (b a) = _
  rw [hb,ha]
  simp [mul_assoc]

/-- The compact differential and its effect on conjugated coordinates.

Blueprint: harish_chandra.inner_coordinates
-/
theorem conjugation_tangent (c : P.group.Coord →ₐ[ℂ] P.group.Coord)
    (hc : ∀ x f, P.group.point x (c f) = P.group.point (k * x * k⁻¹) f) :
    ∃ t : P.group.Lie →ₗ⁅ℂ⁆ P.group.Lie,
      (∀ Y, P.embedding (t Y) = P.adjoint k (P.embedding Y)) ∧
      ∀ Y f, P.group.tangent Y (c f) = P.group.tangent (t Y) f := by
  choose t ht he using P.equivariant k
  let a : P.group.Lie →ₗ⁅ℂ⁆ P.group.Lie :=
    { toFun := t
      map_add' := fun X Y ↦ P.injective (by rw [he,map_add,map_add,map_add,he,he])
      map_smul' := fun z Y ↦ P.injective (by rw [RingHom.id_apply,he,map_smul,map_smul,
        map_smul,he])
      map_lie' := fun {X Y} ↦ P.injective (by rw [he,P.embedding.map_lie,P.map_lie,
        P.embedding.map_lie,he,he]) }
  refine ⟨a,he,fun Y f ↦ ?_⟩
  obtain ⟨b,hb,h₀⟩ := ht Y f
  rw [P.group.separates (show ∀ x, P.group.point x (c f) = P.group.point x b from
    fun x ↦ (hc x f).trans (hb x).symm)]
  exact h₀

end Langlands.HarishChandra
