import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSignedRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSphericalClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactTwoRowRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-! # Realization of petite classes for the based orthogonal Weyl isomorphisms -/

noncomputable section

open Matrix Module Representation RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {F : Type} [AddCommGroup F] [Module ℂ F]
  {η : Type*} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

local instance orthogonalWeylRealizationRealModule (A : Type*) [AddCommGroup A] [Module ℂ A] :
    Module ℝ A := Module.restrictScalars ℝ ℂ A

local instance orthogonalWeylRealizationScalarTower (A : Type*) [AddCommGroup A] [Module ℂ A] :
    IsScalarTower ℝ ℂ A := IsScalarTower.restrictScalars ℝ ℂ A

private def intertwinerCompHom {G H A B : Type*} [Group G] [Group H]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {r : Representation ℂ G A} {s : Representation ℂ G B}
    (i : IntertwiningMap r s) (q : H →* G) : IntertwiningMap (r.comp q) (s.comp q) :=
  ⟨i.toLinearMap, fun g ↦ i.isIntertwining' (q g)⟩

omit [FiniteDimensional ℝ X] [P.IsRootSystem] in
private theorem basedWeylEquiv_eq {G : Type*} [Group G] (g : b.support → G)
    {w w' : G ≃* P.weylGroup}
    (h : ∀ i, w (g i) = weylGroup.ofIdx P i) (h' : ∀ i, w' (g i) = weylGroup.ofIdx P i) :
    w = w' := by
  have he (i : b.support) : w.symm (weylGroup.ofIdx P i) = g i := w.symm_apply_eq.mpr (h i).symm
  have he' (i : b.support) : w'.symm (weylGroup.ofIdx P i) = g i := w'.symm_apply_eq.mpr (h' i).symm
  have heq := weylMulEquiv_eq_of_simple_reflections P b (fun i ↦ (he i).trans (he' i).symm)
  exact congrArg MulEquiv.symm heq

private theorem exists_normalizer_trivial_sphericalEmbedding
    {K E H : Type*} [Group K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]
    [LieGroup I ∞ K] (N : Subgroup K) (M : Subgroup N) [M.Normal]
    (Z : η → GroupLieAlgebra I K) :
    ∃ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap (Representation.trivial ℂ (N ⧸ M) ℂ)
        (normalizerMultiplicityRepresentation M (τ.ρ.comp N.subtype)
          (Representation.trivial ℂ N ℂ)), Function.Injective j := by
  let r := Representation.trivial ℂ K ℂ
  let t := Representation.trivial ℂ N ℂ
  let ρ := normalizerMultiplicityRepresentation M (r.comp N.subtype) t
  let x : NormalizerMultiplicity M (r.comp N.subtype) t := ⟨LinearMap.id, fun g ↦ by
    apply LinearMap.ext
    intro a
    rfl⟩
  have hfix (w : N ⧸ M) : ρ w x = x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    rw [normalizerMultiplicityRepresentation_apply]
    rfl
  let a := LinearMap.toSpanSingleton ℂ _ x
  let j : IntertwiningMap (Representation.trivial ℂ (N ⧸ M) ℂ) ρ := ⟨a, fun w ↦ by
    apply LinearMap.ext
    intro z
    change z • x = ρ w (z • x)
    rw [map_smul, hfix]⟩
  refine ⟨FDRep.of r, trivialComplexRepresentation_smooth, trivialComplexRepresentation_irreducible,
    (trivialComplexRepresentation_level_zero Z).mono (by norm_num), j, fun s t h ↦ ?_⟩
  have hv := congrArg (fun a : NormalizerMultiplicity M (r.comp N.subtype)
    (Representation.trivial ℂ N ℂ) ↦ a.val 1) h
  change s * 1 = t * 1 at hv
  simpa only [mul_one] using hv

local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "𝔬[" J "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)

section TypeB

variable {n : ℕ}
local notation "Jᵦ" => Fin (n + 1)
local notation "Aᵦ" => Unit ⊕ Jᵦ
local notation "Kᵦ" => SO[Aᵦ] × SO[Jᵦ]
local notation "Iᵦ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[Aᵦ]) 𝓘(ℝ, ↥𝔬[Jᵦ])
local notation "eB" => (Function.Embedding.inr : Jᵦ ↪ Aᵦ)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := Jᵦ)).toMonoidHom
set_option quotPrecheck false in
local notation "multB[" τ "]" => normalizerMultiplicityRepresentation Mᵦ
  ((τ : FDRep ℂ Kᵦ).ρ.comp (Nᵦ).subtype) (Representation.trivial ℂ (Nᵦ : Type _) ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Every irreducible petite root Weyl representation of type B embeds
in a spherical compact multiplicity of level at most two for the same
based Weyl identification.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeBCompactWeylRealization
    (s : b.support ≃ Jᵦ)
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (s i) (s j))
    (w : SignedPermutation Jᵦ ≃* P.weylGroup)
    (hw : ∀ i : b.support, w (typeBStandardSimpleReflection n (s i)) = weylGroup.ofIdx P i)
    (Z : η → GroupLieAlgebra Iᵦ Kᵦ) (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z)
    (ρ : Representation ℂ P.weylGroup F) [Representation.IsIrreducible ρ]
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap (ρ.comp (w.toMonoidHom.comp qB)) multB[τ],
        Function.Injective j := by
  let R := ρ.comp (w.toMonoidHom.comp qB)
  obtain ⟨w', hw', casesρ⟩ := petiteWeylRepresentation_typeBC_with_simple_reflections
    (P := P) (b := b) (ρ := ρ) (n := n) (t := .B (n + 1)) (Or.inl rfl) s hC hρ
  have he : w' = w := basedWeylEquiv_eq P b _ hw' hw
  subst w'
  have realize {T : Type} [AddCommGroup T] [Module ℂ T]
      {t : Representation ℂ (SignedPermutation Jᵦ) T}
      (E : Representation.Equiv (ρ.comp w.toMonoidHom) t)
      (τ : FDRep ℂ Kᵦ) (hτ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance τ.ρ)
      (hi : Representation.IsIrreducible τ.ρ)
      (hl : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2)
      (i : IntertwiningMap (t.comp qB) multB[τ]) (hi' : Function.Injective i) :
      ∃ (σ : FDRep ℂ Kᵦ) (hσ : IsSmoothFiniteRepresentation (I := Iᵦ) inferInstance σ.ρ),
        Representation.IsIrreducible σ.ρ ∧
        HasRepresentationLevelAtMost inferInstance σ.ρ hσ Z 2 ∧
        ∃ j : IntertwiningMap R multB[σ], Function.Injective j := by
    let j : IntertwiningMap R (t.comp qB) := intertwinerCompHom E.toIntertwiningMap qB
    exact ⟨τ, hτ, hi, hl, i.comp j, hi'.comp E.injective⟩
  rcases casesρ with E | ⟨k, hk, ⟨E⟩⟩ | ⟨k, hk, ⟨E⟩⟩
  · obtain ⟨E⟩ := E
    obtain ⟨τ, hτ, hi, hl, i, hi'⟩ := exists_normalizer_trivial_sphericalEmbedding Nᵦ Mᵦ Z
    exact realize E τ hτ hi hl i hi'
  · obtain ⟨τ, hτ, hi, hl, i, hi'⟩ := exists_orthogonalCompactInflatedTwoRowRealization_of_embedding
      (Equiv.sumComm Jᵦ Unit) eB (fun _ ↦ rfl) Z hZ k
      (by simpa only [Fintype.card_fin] using hk)
    let d := (twoRowDeletionKernel (ι := Jᵦ) k).toRepresentation
    let j : IntertwiningMap ((d.comp SemidirectProduct.rightHom).comp qB) multB[τ] :=
      ⟨i.toLinearMap, fun g ↦ by
        have hg := DFunLike.congr_fun (orthogonalProductUnsignedWeylAction_typeB (J := Jᵦ)) g
        exact (congrArg (fun u ↦ i.toLinearMap.comp (d u)) hg.symm).trans (i.isIntertwining' g)⟩
    exact realize E τ hτ hi hl j hi'
  · obtain ⟨τ, hτ, hi, hl, i, hi'⟩ :=
      exists_typeBCompactSignedRealization_of_standardGenerators (J := Jᵦ) Z hZ
        k (by simpa only [Fintype.card_fin] using hk)
    exact realize E τ hτ hi hl i hi'

end TypeB

section TypeD

variable {n : ℕ}
local notation "Jᵈ" => Fin (n + 2)
local notation "Kᵈ" => SO[Jᵈ] × SO[Jᵈ]
local notation "Iᵈ" => ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[Jᵈ]) 𝓘(ℝ, ↥𝔬[Jᵈ])
local notation "eD" => (Function.Embedding.refl Jᵈ)
local notation "Nᵈ" => orthogonalProductSplitNormalizer eD
set_option quotPrecheck false in
local notation "Mᵈ" => (typeD_splitWeylAction (J := Jᵈ)).ker
set_option quotPrecheck false in
local notation "qD" => (typeD_splitWeylEquiv (J := Jᵈ)).toMonoidHom
local notation "D" => evenSignedPermutation (ι := Jᵈ)
set_option quotPrecheck false in
local notation "multD[" τ "]" => normalizerMultiplicityRepresentation Mᵈ
  ((τ : FDRep ℂ Kᵈ).ρ.comp (Nᵈ).subtype) (Representation.trivial ℂ (Nᵈ : Type _) ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every irreducible petite root Weyl representation of type D embeds
in a spherical compact multiplicity of level at most two for the same
based Weyl identification, including both middle-degree classes.

Blueprint: unitary_shimura.orthogonal_compact_spherical_classification
-/
theorem exists_typeDCompactWeylRealization
    (hn : 4 ≤ n + 2) (s : b.support ≃ Jᵈ)
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (s i) (s j))
    (w : D ≃* P.weylGroup)
    (hw : ∀ i : b.support, w (typeDStandardSimpleReflection n (s i)) = weylGroup.ofIdx P i)
    (Z : η → GroupLieAlgebra Iᵈ Kᵈ) (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z)
    (ρ : Representation ℂ P.weylGroup F) [Representation.IsIrreducible ρ]
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ (τ : FDRep ℂ Kᵈ) (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap (ρ.comp (w.toMonoidHom.comp qD)) multD[τ],
        Function.Injective j := by
  let R := ρ.comp (w.toMonoidHom.comp qD)
  obtain ⟨w', hw', casesρ⟩ := petiteWeylRepresentation_typeD_with_simple_reflections
    (P := P) (b := b) (ρ := ρ) hn s hC hρ
  have he : w' = w := basedWeylEquiv_eq P b _ hw' hw
  subst w'
  have realize {T : Type} [AddCommGroup T] [Module ℂ T] {t : Representation ℂ D T}
      (E : Representation.Equiv (ρ.comp w.toMonoidHom) t)
      (τ : FDRep ℂ Kᵈ) (hτ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance τ.ρ)
      (hi : Representation.IsIrreducible τ.ρ)
      (hl : HasRepresentationLevelAtMost inferInstance τ.ρ hτ Z 2)
      (i : IntertwiningMap (t.comp qD) multD[τ]) (hi' : Function.Injective i) :
      ∃ (σ : FDRep ℂ Kᵈ) (hσ : IsSmoothFiniteRepresentation (I := Iᵈ) inferInstance σ.ρ),
        Representation.IsIrreducible σ.ρ ∧
        HasRepresentationLevelAtMost inferInstance σ.ρ hσ Z 2 ∧
        ∃ j : IntertwiningMap R multD[σ], Function.Injective j := by
    let j : IntertwiningMap R (t.comp qD) := intertwinerCompHom E.toIntertwiningMap qD
    exact ⟨τ, hτ, hi, hl, i.comp j, hi'.comp E.injective⟩
  rcases casesρ with E | ⟨k, hk, ⟨E⟩⟩ | ⟨k, _, ⟨_, ⟨E⟩⟩ | ⟨hk, a, _, ⟨E⟩⟩⟩
  · obtain ⟨E⟩ := E
    obtain ⟨τ, hτ, hi, hl, i, hi'⟩ := exists_normalizer_trivial_sphericalEmbedding Nᵈ Mᵈ Z
    exact realize E τ hτ hi hl i hi'
  · obtain ⟨τ, hτ, hi, hl, i, hi'⟩ := exists_orthogonalCompactInflatedTwoRowRealization_of_embedding
      (Equiv.sumEmpty Jᵈ Empty) eD (fun _ ↦ rfl) Z hZ k
      (by simpa only [Fintype.card_fin] using hk)
    let q := QuotientGroup.quotientMulEquivOfEq (typeD_splitWeylAction_ker_eq_splitAction (J := Jᵈ))
    let i' := intertwinerCompHom i q.toMonoidHom
    let G := typeDSphericalMultiplicityEquiv_fullSigned (τ.ρ.comp (Nᵈ).subtype)
    let i₀ := G.toIntertwiningMap.comp i'
    let d := (twoRowDeletionKernel (ι := Jᵈ) k).toRepresentation
    let j : IntertwiningMap ((d.comp (SemidirectProduct.rightHom.comp (D).subtype)).comp qD)
        multD[τ] :=
      ⟨i₀.toLinearMap, fun g ↦ by
        have hg := DFunLike.congr_fun (orthogonalProductUnsignedWeylAction_typeD (J := Jᵈ)) g
        exact (congrArg (fun u ↦ i₀.toLinearMap.comp (d u)) hg.symm).trans (i₀.isIntertwining' g)⟩
    exact realize E τ hτ hi hl j (G.injective.comp hi')
  · let j : IntertwiningMap R ((signedSubsetRepresentation (ι := Jᵈ) k).comp
        ((D).subtype.comp qD)) := intertwinerCompHom E.toIntertwiningMap qD
    have hR : Representation.IsIrreducible R :=
      (irreducible_comp_surjective_iff _ (w.surjective.comp
        (typeD_splitWeylEquiv (J := Jᵈ)).surjective) _).mpr inferInstance
    exact exists_typeDCompactSignedRealization k Z
      (hasRepresentationLevelAtMost_orthogonalProductExterior k k Z hZ) R hR j E.injective
  · let S := evenSignedSubsetEigenspace (ι := Jᵈ) k (by simpa only [Fintype.card_fin] using hk) a
    let inc : IntertwiningMap (S.toRepresentation.comp qD)
        ((signedSubsetRepresentation (ι := Jᵈ) k).comp ((D).subtype.comp qD)) :=
      ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
    let j : IntertwiningMap R (S.toRepresentation.comp qD) :=
      intertwinerCompHom E.toIntertwiningMap qD
    have hR : Representation.IsIrreducible R :=
      (irreducible_comp_surjective_iff _ (w.surjective.comp
        (typeD_splitWeylEquiv (J := Jᵈ)).surjective) _).mpr inferInstance
    exact exists_typeDCompactSignedRealization k Z
      (hasRepresentationLevelAtMost_orthogonalProductExterior k k Z hZ) R hR (inc.comp j)
      (Subtype.val_injective.comp E.injective)

end TypeD

end Langlands.RealCoveringGroups
