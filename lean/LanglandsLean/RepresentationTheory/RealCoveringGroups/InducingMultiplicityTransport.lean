import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import Mathlib.RepresentationTheory.Maschke

/-! # Petite Weyl classes and occurrence in contravariant multiplicities -/

noncomputable section

open CategoryTheory Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))

variable {G : Type*} [Group G] (A K : Subgroup G)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)

section Cartan

variable {F V : Type*} [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V]
  {δ : Representation ℂ ↥(A ⊓ K) F} {μ : Representation ℂ K V}

variable {F' : Type*} [AddCommGroup F'] [Module ℂ F']
  {δ' : Representation ℂ ↥(A ⊓ K) F'} {τ₀ : Representation ℂ K F'}
  {μ₀ : Representation ℂ K F} (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ) (hδ' : τ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ')

/-- Composition with an isomorphism of inducing extensions intertwines the
two Weyl actions on the contravariant multiplicities. -/
def compactMultiplicityRepresentationCongrInducing (e : μ₀.Equiv τ₀) :
    (compactMultiplicityRepresentation (μ := μ) hδ).Equiv
      (compactMultiplicityRepresentation (μ := μ) hδ') := by
  let eM : δ.Equiv δ' := by
    rw [← hδ, ← hδ']
    exact Representation.Equiv.mk e.toLinearEquiv (fun m ↦ e.isIntertwining' (iM m))
  let L : CompactMultiplicity A K δ μ ≃ₗ[ℂ] CompactMultiplicity A K δ' μ :=
    { toFun := fun f ↦ eM.toIntertwiningMap.comp f
      invFun := fun f ↦ eM.symm.toIntertwiningMap.comp f
      left_inv := fun f ↦ by ext v; exact eM.symm_apply_apply (f v)
      right_inv := fun f ↦ by ext v; exact eM.apply_symm_apply (f v)
      map_add' := fun f g ↦ by ext v; exact map_add eM (f v) (g v)
      map_smul' := fun c f ↦ by ext v; exact map_smul eM c (f v) }
  have heM (v : F) : eM v = e v := by subst δ; subst δ'; rfl
  refine Representation.Equiv.mk L ?_
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  ext f v
  change eM (compactMultiplicityRepresentation hδ (QuotientGroup.mk n) f v) =
    compactMultiplicityRepresentation hδ' (QuotientGroup.mk n) (L f) v
  rw [compactMultiplicityRepresentation_apply, compactMultiplicityRepresentation_apply]
  change eM (μ₀ (iN n) (f (μ (iN n⁻¹) v))) = τ₀ (iN n) (eM (f (μ (iN n⁻¹) v)))
  simp only [heM]
  exact e.toIntertwiningMap.isIntertwining μ₀ τ₀ _ _

end Cartan


end Langlands.RealCoveringGroups
