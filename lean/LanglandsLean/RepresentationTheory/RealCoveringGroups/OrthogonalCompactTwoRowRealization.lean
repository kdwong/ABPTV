import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization

/-! # Compact realizations of inflated two-row classes in split orthogonal coordinates -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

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

end Langlands.RealCoveringGroups
