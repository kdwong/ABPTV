import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizerIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSpinCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-! Isotypy and the actual tensor factor of the right compact normalizer. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold MonoidAlgebra TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- For a finite group over the complex numbers, a nonzero map to an
irreducible representation gives an injective intertwiner in the other
direction, by Maschke's theorem. -/
theorem exists_injective_intertwiner_of_nonzero_irreducible_quotient
    {H V F : Type*} [Group H] [Finite H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
    (τ : Representation ℂ H V) (δ : Representation ℂ H F) [IsIrreducible δ]
    (f : IntertwiningMap τ δ) (hf : f ≠ 0) :
    ∃ g : IntertwiningMap δ τ, Function.Injective g := by
  have hs := (IsIrreducible.surjective_or_eq_zero f).resolve_right hf
  let A := IntertwiningMap.equivLinearMapAsModule τ δ f
  letI : Module.Projective ℂ[H] (Representation.asModule δ) :=
    Module.projective_of_isSemisimpleRing _ _
  obtain ⟨b, hb⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let g := (IntertwiningMap.equivLinearMapAsModule δ τ).symm b
  have hfg (v : F) : f (g v) = v := DFunLike.congr_fun hb v
  refine ⟨g, fun x y h ↦ ?_⟩
  exact (hfg x).symm.trans ((congrArg f h).trans (hfg y))

variable {n : ℕ} {R V F : Type*} [Group R]

local notation "J" => Fin (n + 1)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

local notation "N" => typeBRightCompactNormalizer C
local notation "D" => (typeBRightCompactNormalizerPermutation C).ker
local notation "Γ" => C.preimage Dₛ

/-- The actual Cartan denominator of the right monomial normalizer is
the original inverse image of the determinant-one diagonal signs. -/
def typeBRightCompactNormalizerCartanEquiv : D ≃* Γ :=
  (MulEquiv.subgroupCongr (typeBRightCompactNormalizerPermutation_ker C)).trans
    (Subgroup.subgroupOfEquivOfLe (typeBRightCompactCartan_le_normalizer C))

@[simp] theorem typeBRightCompactNormalizerCartanEquiv_val (d : D) :
    (typeBRightCompactNormalizerCartanEquiv C d : R) = d.val.val := rfl

variable [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]

local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

local instance rightTensorRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- A genuine right compact petite type containing the genuine inducing
type has an irreducible quotient multiplicity factor on the actual right
normalizer. Its restriction is the evaluation tensor product with the
constructed half-level compact extension. The original contravariant
multiplicity is the dual of this quotient factor. -/
theorem exists_typeBRightCompactNormalizer_tensor_of_inducing_occurrence
    (ρ : Representation ℂ R V) [IsIrreducible ρ] (hgρ : C.IsGenuine ρ)
    (δ : Representation ℂ Γ F) [IsIrreducible δ]
    (hgδ : (preimageCover C Dₛ).IsGenuine δ)
    (f : IntertwiningMap (ρ.comp (Γ).subtype) δ) (hf : f ≠ 0) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      ∃ (μ₀ : Representation ℂ R F)
        (hμ₀ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μ₀),
        μ₀.comp (Γ).subtype = δ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ₀ hμ₀
          (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation C hp e)
            (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) ∧
        let ρN := ρ.comp (N).subtype
        let μN := μ₀.comp (N).subtype
        let σ := normalizerMultiplicityRepresentation D μN ρN
        IsIrreducible σ ∧
        IsIsotypicOfType ℂ[D] (Representation.asModule (ρN.comp (D).subtype))
          (Representation.asModule (μN.comp (D).subtype)) ∧
        Nonempty (Representation.Equiv (normalizerTensorRepresentation D μN σ) ρN) ∧
        Nonempty (Representation.Equiv
          (normalizerMultiplicityRepresentation D ρN μN) σ.dual) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  letI : Finite Γ := finite_typeBRightCompactCartan C
  letI : Finite N := finite_typeBRightCompactNormalizer C
  letI : Finite D := inferInstance
  obtain ⟨_, μ₀, _, hres, hg₀, hi₀, hμ₀, hhalf⟩ :=
    exists_typeB_right_inducing_spin_extension C hp E hz hx δ inferInstance hgδ
  let ρN := ρ.comp (N).subtype
  let μN := μ₀.comp (N).subtype
  let eΓ := typeBRightCompactNormalizerCartanEquiv C
  have hμD : μN.comp (D).subtype = δ.comp eΓ.toMonoidHom := by
    apply DFunLike.ext
    intro d
    change μ₀ d.val.val = δ (eΓ d)
    rw [← typeBRightCompactNormalizerCartanEquiv_val C d]
    exact DFunLike.congr_fun hres (eΓ d)
  letI : IsIrreducible (δ.comp eΓ.toMonoidHom) :=
    (irreducible_comp_surjective_iff eΓ.toMonoidHom eΓ.surjective δ).mpr inferInstance
  letI : IsIrreducible (μN.comp (D).subtype) := hμD.symm ▸ inferInstance
  letI : IsIrreducible ρN :=
    isIrreducible_typeBRightCompactNormalizer_of_petite C hp E hz hx inferInstance ρ hgρ hρ hlevel
  obtain ⟨g, hginj⟩ := exists_injective_intertwiner_of_nonzero_irreducible_quotient
    (ρ.comp (Γ).subtype) δ f hf
  let gD : IntertwiningMap (μN.comp (D).subtype) (ρN.comp (D).subtype) :=
    { toLinearMap := g.toLinearMap
      isIntertwining' d := by
        have h := g.isIntertwining' (eΓ d)
        have h₀ := DFunLike.congr_fun hres (eΓ d)
        change g.toLinearMap.comp (δ (eΓ d)) =
          (ρ (eΓ d : R)).comp g.toLinearMap at h
        change μ₀ (eΓ d : R) = δ (eΓ d) at h₀
        rw [← h₀] at h
        change g.toLinearMap.comp (μ₀ d.val.val) = (ρ d.val.val).comp g.toLinearMap
        simpa only [eΓ, typeBRightCompactNormalizerCartanEquiv_val] using h }
  have hgD : Function.Injective gD := fun x y h ↦ hginj h
  let σ := normalizerMultiplicityRepresentation D μN ρN
  have hiσ : IsIrreducible σ := normalizerMultiplicity_irreducible_of_contains D μN ρN gD hgD
  have hiso := normalizerRestriction_isIsotypic_of_contains D μN ρN gD hgD
  let T := normalizerMultiplicityEvaluationEquiv_of_finite D μN ρN gD hgD
  let Q := normalizerMultiplicityDualEquiv D μN ρN
  exact ⟨μ₀, hμ₀, hres, hg₀, hi₀, hhalf, hiσ, hiso, ⟨T⟩, ⟨Q⟩⟩

end Langlands.RealCoveringGroups
