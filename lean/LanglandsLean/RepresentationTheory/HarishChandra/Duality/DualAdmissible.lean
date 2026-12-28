import LanglandsLean.RepresentationTheory.HarishChandra.Duality.FiniteTranspose
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity

/-! # Admissibility of the finite contragredient -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V U : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {π : Representation ℂ K U}
  (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)

include hG hr ha

/-- Maps from an admissible representation to a finite rational type
form a finite-dimensional space as well.

Blueprint: harish_chandra.dual_admissible
-/
theorem finite_opposite_intertwining (hπ : G.IsRational π) :
    Module.Finite ℂ (ρ.IntertwiningMap π) := by
  have := finite_intertwining hG ha hπ
  have : Module.Finite ℂ (π.IntertwiningMap π) :=
    Module.Finite.of_injective (IntertwiningMap.toLinearMapl π π)
      (fun _ _ h ↦ DFunLike.ext _ _ fun v ↦ LinearMap.congr_fun h v)
  apply Module.Finite.of_injective (IntertwiningMap.llcomp π ρ π)
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  let B := b.range _ _
  let q : ρ.IntertwiningMap B.toRepresentation :=
    ⟨b.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun v ↦
      Subtype.ext (b.isIntertwining _ _ k v)⟩
  obtain ⟨r,hr'⟩ := equivariant_retraction (hπ.semisimple hG) B
  obtain ⟨a,he⟩ := exists_intertwining_lift_of_semisimple (hr.semisimple hG) q
    b.toLinearMap.surjective_rangeRestrict r
  refine DFunLike.ext _ _ fun v ↦ ?_
  have hv : q (a (b v)) = q v := (he (b v)).trans (hr' (q v))
  have hz : b (a (b v)) = 0 := DFunLike.congr_fun (LinearMap.congr_fun hb a) (b v)
  exact (congrArg Subtype.val hv.symm).trans hz

/-- Admissibility is preserved by the finite contragredient.

Blueprint: harish_chandra.dual_admissible
-/
theorem dual_admissible : G.FiniteMultiplicities (dual ρ) := by
  intro U hU hU' _ π hπ _
  have := finite_opposite_intertwining hG hr ha (rational_finite_dual hπ)
  let j : (π.IntertwiningMap (dual ρ)) →ₗ[ℂ] (ρ.IntertwiningMap π.dual) :=
    { toFun := fun b ↦ ⟨((finitePart ρ.dual).toSubmodule.subtype.comp b.toLinearMap).flip,
        fun k ↦ LinearMap.ext fun v ↦ LinearMap.ext fun u ↦ by
          change (b u).val (ρ k v) = (b (π k⁻¹ u)).val v
          rw [b.isIntertwining]
          change _ = (b u).val (ρ (k⁻¹)⁻¹ v)
          rw [inv_inv]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective j (fun a b h ↦
    DFunLike.ext _ _ fun u ↦ Subtype.ext (LinearMap.ext fun v ↦
      LinearMap.congr_fun (DFunLike.congr_fun h v) u))

end Langlands.HarishChandra
