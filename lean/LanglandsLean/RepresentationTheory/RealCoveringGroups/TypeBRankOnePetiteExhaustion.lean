import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactExteriorExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactPetiteFamilies

/-! # The rank-one case of the spherical petite compact exhaustion -/

noncomputable section

open Matrix Representation Module
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J U : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  [Fintype U] [DecidableEq U]

local instance rankOnePetiteRealModule (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X
local instance rankOnePetiteScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

local notation "J₀" => Unit ⊕ₗ J
local notation "O[" T "]" => (Matrix.specialOrthogonalGroup T ℝ : Type _)
local notation "𝔬[" T "]" => (LieAlgebra.Orthogonal.so T ℝ).toSubmodule
local notation "K" => O[J₀] × O[J]
local notation "Iₖ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[J₀]) 𝓘(ℝ, ↥𝔬[J])
local notation "ed" => (Function.Embedding.inr : J ↪ J₀)
local notation "N" => orthogonalProductSplitNormalizer ed
local notation "M" => (orthogonalProductSplitWeylAction ed).ker
local notation "triv" => Representation.trivial ℂ N ℂ

private theorem specialOrthogonal_eq_one_of_card_one
    (hcard : Fintype.card J = 1) (g : O[J]) : g = 1 := by
  let : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  have hd := (Matrix.det_eq_elem_of_card_eq_one hcard i).symm.trans
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2
  change g.val i i = (1 : Matrix J J ℝ) i i
  simpa only [Matrix.one_apply, ite_true] using hd

set_option maxHeartbeats 500000 in
/-- In rank one the doubled root bound leaves exactly the trivial type
and the two middle exterior characters in Lemma 12.9.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem typeB_rankOne_compactTable_exhaustion
    (hcard : Fintype.card J = 1)
    (τ : FDRep ℂ K) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ.ρ)
    (a : Fin 2 ⊕ U ≃ J₀)
    (hs : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (rootCompactGenerator (orthogonalDoubledPlaneRotation (Q := J) a)
        (orthogonalDoubledPlaneRotation_zero a))).HasEigenvalue z → ‖z‖ ≤ 2)
    [hSpherical : Nontrivial (NormalizerMultiplicity M (τ.ρ.comp (N).subtype) triv)] :
    IsTypeBCompactTableType τ.ρ := by
  classical
  obtain ⟨δ, η, hδi, hηi, hδ, hη, ⟨F⟩⟩ :=
    exists_smooth_irreducible_externalTensorProduct_factors τ hτ
  let : Representation.IsIrreducible δ.ρ := hδi
  let : Representation.IsIrreducible η.ρ := hηi
  let : Nontrivial (Representation.asModule η.ρ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ O[J]) (Representation.asModule η.ρ)
  let : Nontrivial η := (Representation.asModuleEquiv η.ρ).symm.toEquiv.nontrivial
  have hη₀ : η.ρ = 1 := by
    apply MonoidHom.ext
    intro g
    rw [specialOrthogonal_eq_one_of_card_one hcard g, map_one]
    rfl
  obtain ⟨G⟩ := nonempty_compactEquiv_trivial_of_eq_one η.ρ hη₀
  let j : IntertwiningMap η.ρ (compactExteriorPowerRepresentation (ι := J) 0) :=
    ((G.trans (compactExteriorPowerZeroEquiv (J := J)).symm)).toIntertwiningMap
  have hj : Function.Injective j :=
    (G.trans (compactExteriorPowerZeroEquiv (J := J)).symm).injective
  let π := Representation.tprod (δ.ρ.comp (MonoidHom.fst O[J₀] O[J]))
    (η.ρ.comp (MonoidHom.snd O[J₀] O[J]))
  have hπ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance π :=
    isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance τ.ρ π
      hτ F.toLinearMap F.injective (F.toIntertwiningMap.isIntertwining _ _)
  let Z (_ : Unit) := rootCompactGenerator (I := Iₖ)
    (orthogonalDoubledPlaneRotation (Q := J) a) (orthogonalDoubledPlaneRotation_zero a)
  have hτZ : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 :=
    ⟨by norm_num, fun _ ↦ hs⟩
  have hπZ := (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance π τ.ρ
    hπ hτ F Z 2).mpr hτZ
  have hδ₁ := externalTensor_orthogonalDoubledPlaneWeightBound δ.ρ η.ρ hδ hη hπ a a
    (hπZ.2 ())
  obtain ⟨r, hr, i, hi, _⟩ :=
    exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
      a inferInstance δ.ρ hδ 1 (by norm_num) (by simpa using hδ₁)
  let πN := Representation.tprod
    (δ.ρ.comp ((MonoidHom.fst O[J₀] O[J]).comp (N).subtype))
    (η.ρ.comp ((MonoidHom.snd O[J₀] O[J]).comp (N).subtype))
  let F' : Representation.Equiv πN (τ.ρ.comp (N).subtype) :=
    Representation.Equiv.mk F.toLinearEquiv (fun g ↦ F.isIntertwining' g.val)
  let H := normalizerSphericalMultiplicityEquiv_precomp M F'
  let hnSpherical : Nontrivial (NormalizerMultiplicity M πN triv) :=
    H.toLinearEquiv.symm.toEquiv.nontrivial
  have hr' : 2 * r ≤ Fintype.card J + 1 := by
    change r ≤ Fintype.card (Unit ⊕ J) / 2 at hr
    simp only [Fintype.card_sum, Fintype.card_unit] at hr
    omega
  obtain ⟨b, hb, hC⟩ := typeB_compactEquiv_table_of_exteriorEmbeddings
    δ.ρ η.ρ r 0 hr' (by omega) i j hi hj (hSpherical := hnSpherical)
  rcases hC with ⟨hn, ⟨E⟩⟩ | ⟨h, c, hc, ⟨E⟩⟩
  · exact Or.inr (Or.inl ⟨0, b, by omega, by omega, hn, ⟨F.symm.trans E⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨0, b, h, c, hc, ⟨F.symm.trans E⟩⟩))

end Langlands.RealCoveringGroups
