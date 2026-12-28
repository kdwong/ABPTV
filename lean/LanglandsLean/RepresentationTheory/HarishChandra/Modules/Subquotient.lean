import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Category

/-! # Stable subspaces and their quotients -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

open CategoryTheory CategoryTheory.Limits

/-- Stability under the two actions suffices for stability under all words.

Blueprint: harish_chandra.pair_category
-/
def stable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (S : Submodule ℂ V)
    (hK : ∀ k, S ≤ S.comap (ρ k)) (hL : ∀ X, S ≤ S.comap (σ X)) :
    Subrepresentation (joint ρ σ) := by
  refine ⟨S, fun m v hv ↦ ?_⟩
  induction m using FreeMonoid.inductionOn generalizing v with
  | one => simpa using hv
  | of a => cases a with
    | inl k => exact hK k hv
    | inr X => exact hL X hv
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha _ (hb _ hv)

namespace GK

universe u

variable {X Y : GK.{u} P} (S : Subrepresentation X.obj.ρ)

private def inclusionRep : (Rep.of S.toRepresentation : Rep.{u} ℂ (FreeMonoid (K ⊕ g))) ⟶ X.obj :=
  Rep.ofHom ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩

private def projectionRep : X.obj ⟶ Rep.of (X.obj.ρ.quotient S.toSubmodule
    (fun m _ h ↦ S.apply_mem_toSubmodule m h)) :=
  Rep.ofHom ⟨S.toSubmodule.mkQ, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩

/-- The algebraic pair module on a stable subspace.

Blueprint: harish_chandra.pair_category
-/
def submodule : GK.{u} P :=
  have : Mono (inclusionRep S) := (Rep.mono_iff_injective _).mpr S.toSubmodule.subtype_injective
  ⟨_, (algebraic.{u} P).prop_of_mono (inclusionRep S) X.property⟩

/-- The quotient by a stable subspace, with both induced actions.

Blueprint: harish_chandra.pair_category
-/
def quotient : GK.{u} P :=
  have : Epi (projectionRep S) := (Rep.epi_iff_surjective _).mpr S.toSubmodule.mkQ_surjective
  ⟨_, (algebraic.{u} P).prop_of_epi (projectionRep S) X.property⟩

def inclusion : submodule S ⟶ X := ObjectProperty.homMk (inclusionRep S)

def projection : X ⟶ quotient S := ObjectProperty.homMk (projectionRep S)

/-- The kernel is the stable nullspace of the simultaneous intertwiner. -/
abbrev nullspace (f : X ⟶ Y) : GK.{u} P := submodule (X := X) (f.hom.hom.ker _ _)

/-- The cokernel is the quotient by the stable range. -/
abbrev quotientRange (f : X ⟶ Y) : GK.{u} P := quotient (X := Y) (f.hom.hom.range _ _)

end GK

end Langlands.HarishChandra

