import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSignedRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSphericalClassification

/-! # Realization of petite classes for the based orthogonal Weyl isomorphisms -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {T J U P Q : Type} [Fintype T] [Fintype J] [Fintype U] [Fintype P] [Fintype Q]
  [DecidableEq T] [LinearOrder J] [DecidableEq U] [DecidableEq P] [DecidableEq Q]
  [Nonempty J]

local notation "SO[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "S₁" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so T ℝ)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "K₁₂" => (SO[T] × SO[J])
local notation "I₁₂" => (ModelWithCorners.prod 𝓘(ℝ, ↥S₁) 𝓘(ℝ, ↥S₂))
local notation "W[" j "]" => (⋀[ℂ]^j (J → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "L[" j "," x "]" => compactExteriorTensorOrbitSpan j x
set_option quotPrecheck false in
local notation "shared[" s "]" =>
  (⟨fun j ↦ s (.inl j), fun _ _ h ↦ Sum.inl.inj (Equiv.injective s h)⟩ : J ↪ T)

local instance orbitModule (j : ℕ) (x : V[j]) : Module ℂ ↥(L[j,x]).toSubmodule :=
  (L[j,x]).toSubmodule.module

local instance orbitAddCommGroup (j : ℕ) (x : V[j]) :
    AddCommGroup ↥(L[j,x]).toSubmodule := Module.addCommMonoidToAddCommGroup ℂ

local instance orbitRealModule (j : ℕ) (x : V[j]) :
    Module ℝ ↥(L[j,x]).toSubmodule := Module.restrictScalars ℝ ℂ _

local instance orbitScalarTower (j : ℕ) (x : V[j]) :
    IsScalarTower ℝ ℂ ↥(L[j,x]).toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Every positive-degree two-row class inflated along the unsigned orthogonal
Weyl action occurs in a smooth irreducible compact representation of level at
most two for the standard orthogonal generators.

Blueprint: unitary_shimura.orthogonal_compact_two_row_realization
-/
theorem exists_orthogonalCompactInflatedTwoRowRealization
    (s : J ⊕ U ≃ T) {η : Type*} (Z : η → GroupLieAlgebra I₁₂ K₁₂)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := P) (V := Q) Z)
    (k : ℕ) (hcard : 2 * (k + 1) ≤ Fintype.card J) :
    let e := shared[s]
    let N := orthogonalProductSplitNormalizer e
    let M := (orthogonalProductSplitWeylAction e).ker
    let t := (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
      (orthogonalProductUnsignedWeylAction e)
    ∃ (τ : FDRep ℂ K₁₂)
      (hτ : IsSmoothFiniteRepresentation (I := I₁₂) (inferInstance : Module.Finite ℂ τ) τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap t (normalizerMultiplicityRepresentation M
        (τ.ρ.comp N.subtype) (Representation.trivial ℂ N ℂ)), Function.Injective j := by
  intro e N M t
  classical
  obtain ⟨p⟩ : Nonempty (Fin (k + 1) × Bool ↪ J) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hcard)
  let c : Fin (k + 1) → ℂ := fun _ ↦ Complex.I
  have hc (i) : c i * c i = -1 := Complex.I_mul_I
  let w := coordinatePairWedge p c
  let x := w ⊗ₜ[ℂ] w
  let O := L[k+1,x]
  let ρ := O.toRepresentation
  let hV : Module.Finite ℂ V[k+1] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ J).exteriorPower (k + 1))
      ((Pi.basisFun ℂ J).exteriorPower (k + 1)))
  let hL : Module.Finite ℂ ↥O.toSubmodule := by
    let : IsNoetherian ℂ V[k+1] :=
      @isNoetherian_of_isNoetherianRing_of_finite ℂ V[k+1] _ _ _ _ hV
    exact Module.Finite.of_injective (R := ℂ) (S := ℂ) (N := V[k+1])
      O.toSubmodule.subtype Subtype.val_injective
  obtain ⟨hs, hl⟩ := exists_smooth_level_two_compactExteriorTensorOrbit_cayley
    (fun f : Fin 2 ⊕ Q ≃ J ↦ f) (k + 1) x hV hL
  let p₂ := MonoidHom.snd SO[T] SO[J]
  let hs₂ := hs.comp p₂ (contMDiff_snd : ContMDiff I₁₂ 𝓘(ℝ, ↥S₂) ∞ p₂)
  have hl₂ := hasRepresentationLevelAtMost_orthogonalProduct_comp_snd hL ρ hs Z hZ 2 hl
  let q := orthogonalProductTypeAQuotientProjection s
  let a := typeACompactWeylEquiv (ι := J)
  have hq : a.toMonoidHom.comp q = orthogonalProductUnsignedWeylAction e :=
    orthogonalProductTypeAQuotientProjection_permutation s
  have hp : Function.Surjective (orthogonalProductUnsignedWeylAction e) := by
    rw [← hq]
    exact a.surjective.comp (orthogonalProductTypeANormalizerProjection_quotient_surjective s)
  have ht : Representation.IsIrreducible t :=
    (irreducible_comp_surjective_iff (orthogonalProductUnsignedWeylAction e) hp _).mpr
      (twoRowDeletionKernel_irreducible hcard)
  let A := specialLinearDiagonalCartan J
  let K := specialLinearOrthogonalSubgroup J
  let Nₐ := K ⊓ Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup J ℝ))
  let Mₐ := A.subgroupOf Nₐ
  let R := normalizerMultiplicityRepresentation Mₐ
    (ρ.comp typeACompactNormalizerToOrthogonal) (Representation.trivial ℂ Nₐ ℂ)
  let E := typeAExteriorTensorOrbitNormalizerSphericalEquiv k p c hc hcard
  let F := orthogonalProductSphericalMultiplicityEquiv_typeA_pullback s ρ
  have E' : Representation.Equiv (R.comp q) t := by
    change Representation.Equiv (R.comp q)
      ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp
        (orthogonalProductUnsignedWeylAction e))
    rw [← hq, ← MonoidHom.comp_assoc]
    exact Representation.Equiv.mk E.toLinearEquiv (fun g ↦ E.isIntertwining' (q g))
  let G := E'.symm.trans F
  exact exists_smooth_bounded_summand_of_normalizerSphericalEmbedding (I' := I₁₂)
    N M (ρ.comp p₂) hL hs₂ Z 2 hl₂ t ht G.toIntertwiningMap G.toLinearEquiv.injective

/-- The two-row realization using a specified shared-coordinate embedding. -/
theorem exists_orthogonalCompactInflatedTwoRowRealization_of_embedding
    (s : J ⊕ U ≃ T) (e : J ↪ T) (he : ∀ j, e j = s (.inl j))
    {η : Type*} (Z : η → GroupLieAlgebra I₁₂ K₁₂)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := P) (V := Q) Z)
    (k : ℕ) (hcard : 2 * (k + 1) ≤ Fintype.card J) :
    let N := orthogonalProductSplitNormalizer e
    let M := (orthogonalProductSplitWeylAction e).ker
    let t := (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
      (orthogonalProductUnsignedWeylAction e)
    ∃ (τ : FDRep ℂ K₁₂)
      (hτ : IsSmoothFiniteRepresentation (I := I₁₂) (inferInstance : Module.Finite ℂ τ) τ.ρ),
      Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ τ) τ.ρ hτ Z 2 ∧
      ∃ j : IntertwiningMap t (normalizerMultiplicityRepresentation M
        (τ.ρ.comp N.subtype) (Representation.trivial ℂ N ℂ)), Function.Injective j := by
  have hs : e = shared[s] := Function.Embedding.ext he
  subst e
  exact exists_orthogonalCompactInflatedTwoRowRealization s Z hZ k hcard

end

open Matrix Module Representation RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {F : Type} [AddCommGroup F] [Module ℂ F]
  {η : Type*} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

attribute [local instance] complexModuleReal complexModuleScalarTower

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
