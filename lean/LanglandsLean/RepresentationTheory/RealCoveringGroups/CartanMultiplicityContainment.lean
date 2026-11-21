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

theorem nontrivial_compactMultiplicity_iff_contains [Finite ↥(A ⊓ K)] [Representation.IsIrreducible δ] :
    Nontrivial (CompactMultiplicity A K δ μ) ↔
      ∃ f : IntertwiningMap δ (μ.comp iM), Function.Injective f := by
  let : NeZero (Nat.card ↥(A ⊓ K) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  constructor
  · intro hn
    letI := hn
    obtain ⟨f, hf⟩ := exists_ne (0 : CompactMultiplicity A K δ μ)
    have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf
    let f' := IntertwiningMap.equivLinearMapAsModule (μ.comp iM) δ f
    let e := f'.quotKerEquivOfSurjective hsurj
    obtain ⟨Q, hQ⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.ker f')
    let t := (LinearMap.ker f').quotientEquivOfIsCompl Q hQ
    let L := Q.subtype.comp (t.toLinearMap.comp e.symm.toLinearMap)
    exact ⟨(IntertwiningMap.equivLinearMapAsModule δ (μ.comp iM)).symm L,
      Q.subtype_injective.comp (t.injective.comp e.symm.injective)⟩
  · rintro ⟨f, hf⟩
    let f' := IntertwiningMap.equivLinearMapAsModule δ (μ.comp iM) f
    obtain ⟨g, hg⟩ :=
      MonoidAlgebra.exists_leftInverse_of_injective f' (LinearMap.ker_eq_bot.mpr hf)
    let g' := (IntertwiningMap.equivLinearMapAsModule (μ.comp iM) δ).symm g
    letI : Nontrivial δ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ ↥(A ⊓ K)) δ.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : δ.asModule)
    have hgv : g (f' v) = v := DFunLike.congr_fun hg v
    exact ⟨g', 0, fun hz ↦ hv (hgv.symm.trans (by
      have h := DFunLike.congr_fun hz (f v)
      exact h))⟩


end Cartan

end Langlands.RealCoveringGroups
