import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorSpinMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordHodge

/-! # The signed subset rows of the covering type D table -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open Representation
open scoped MonoidAlgebra TensorProduct
variable {N K V F W : Type*} [Group N] [Group K]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence with a normalizer tensor product identifies the
contravariant multiplicity with the dual of the Weyl factor. When that
factor is irreducible, the compact representation is irreducible. -/
theorem typeDSpinRow_irreducible_and_multiplicity
    (D : Subgroup N) [D.Normal] [Finite D] (i : N →* K)
    (μ₀ : Representation ℂ K F) (μ : Representation ℂ K V)
    (σ : Representation ℂ (N ⧸ D) W)
    [IsIrreducible ((μ₀.comp i).comp D.subtype)] [IsIrreducible σ]
    (T : Representation.Equiv (normalizerTensorRepresentation D (μ₀.comp i) σ) (μ.comp i)) :
    IsIrreducible μ ∧
    IsIsotypicOfType ℂ[D] (Representation.asModule ((μ.comp i).comp D.subtype))
      (Representation.asModule ((μ₀.comp i).comp D.subtype)) ∧
    Nonempty (Representation.Equiv (normalizerMultiplicityRepresentation D (μ.comp i) (μ₀.comp i))
      σ.dual) := by
  let ρ₀ := μ₀.comp i
  let ρ := μ.comp i
  let R := normalizerTensorRepresentation D ρ₀ σ
  let δ := ρ₀.comp D.subtype
  letI : IsIrreducible R := normalizerTensorRepresentation_irreducible D ρ₀ σ
  letI : IsIrreducible ρ := irreducible_of_representationEquiv T.symm
  refine ⟨isIrreducible_of_restriction μ i, ?_, ?_⟩
  · have hR : IsIsotypicOfType ℂ[D] (Representation.asModule (R.comp D.subtype))
        (Representation.asModule δ) := by
      dsimp only [R]
      rw [normalizerTensorRepresentation_restrict]
      exact isotypic_of_multiplicityEvaluation_surjective δ _
        (multiplicityEvaluation_tensor_surjective (E := W) δ)
    let e : Representation.Equiv (ρ.comp D.subtype) (R.comp D.subtype) :=
      Representation.Equiv.mk T.symm.toLinearEquiv (fun g ↦ T.symm.isIntertwining' g.val)
    let a := IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
    exact hR.of_injective a e.injective
  · let U := (normalizerTensorUnitEquiv D ρ₀ σ).trans (normalizerMultiplicityEquiv D ρ₀ T)
    let e : Representation.Equiv (normalizerMultiplicityRepresentation D ρ₀ ρ).dual σ.dual :=
      Representation.Equiv.mk U.toLinearEquiv.dualMap (fun g ↦ by
        ext l w
        exact congrArg l (U.toIntertwiningMap.isIntertwining _ _ g⁻¹ w).symm)
    exact ⟨(normalizerMultiplicityDualEquiv D ρ₀ ρ).trans e⟩
end
open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module RealCoveringGroup Representation Set
open scoped TensorProduct
set_option quotPrecheck false
set_option Elab.async false
variable {J : Type} {L R F : Type*} [Fintype J] [LinearOrder J] [Group L] [Group R]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "W" => evenSignedPermutation (ι := J)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R) (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "C₀" => CliffordAlgebra.even Q
local notation "π" => CL.proj.prodMap CR.proj
local notation "N" => Subgroup.comap π Nₘ
local notation "w" => spinProductNormalizerWeylAction CL CR
local notation "D" => MonoidHom.ker w
local notation "p" => MonoidHom.subgroupComap π Nₘ
local notation "pₗ" => CL.proj.comp (MonoidHom.fst L R)

variable (E : R ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)))
local notation "pᵣ" => E.toMonoidHom.comp (MonoidHom.snd L R)
local notation "i" => MonoidHom.comp pᵣ (Subgroup.subtype N)

variable (ρ : CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)) →ₐ[ℝ]
  Module.End ℂ F) (hs : s ≠ 0) (j : J) (k : ℕ)
local notation "μ₀" => (MonoidHom.comp (ρ.toMonoidHom.comp evenCliffordSpinInclusion) pᵣ :
  Representation ℂ (L × R) F)
local notation "τ" => (MonoidHom.comp
  (cliffordConjugatedSpinRepresentation ρ (spinDegreeCorrectionUnit s hs j k)
    ((-1 : ℝ) ^ k) (spinDegreeSign_sq k) (spinDegreeCorrectionUnit_involute s hs j k)) pᵣ :
  Representation ℂ (L × R) F)
local notation "wq" => QuotientGroup.kerLift w

/-- The full exterior-spin restriction is the tensor of the signed subset
action with the original spin extension of the inducing Cartan type. -/
theorem nonempty_typeDSpinExteriorNormalizerTensor
    (hE : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (E g) : Module.End ℝ (J → ℝ))) :
    Nonempty (Representation.Equiv
      (normalizerTensorRepresentation (E := powersetCard J k → ℂ) D ((μ₀).comp (N).subtype)
        ((signedSubsetRepresentation k).comp ((W).subtype.comp wq)))
      ((Representation.tprod ((compactExteriorPowerRepresentation (ι := J) k).comp pₗ) τ).comp
        (N).subtype)) := by
  obtain ⟨T, _⟩ := exists_typeDExteriorSpinCliffordTensorEquiv s hs k j p i
    (fun g ↦ hE g.val.2) ρ
  exact ⟨T⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the Hodge constituent of exterior sign $\sigma$, the normalized
middle subset sign is $\sigma\epsilon$, where $\epsilon=(-1)^k\eta$
is the target spin sign and $\eta$ is the inducing sign. -/
theorem nonempty_typeDSpinMiddleExteriorNormalizerTensor
    (hE : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (E g) : Module.End ℝ (J → ℝ)))
    (hk : 2 * k = Fintype.card J) (η σ : ℂ) (hη : η * η = 1)
    (hσ : σ * σ = 1)
    (hΩ : ρ (spinCliffordVolume s (by rw [← hk]; exact even_two_mul k)) =
      ((s : ℂ) ^ k * (-Complex.I) ^ k * η) • (1 : Module.End ℂ F)) :
    let ε := (-1 : ℂ) ^ k * η
    let c := typeDExteriorSpinHodgePhase k * σ
    let ϕ : Representation ℂ W
      (evenSignedSubsetEigenspace (ι := J) k hk ((-1 : ℂ) ^ k * (σ * ε))).toSubmodule :=
        (evenSignedSubsetEigenspace (ι := J) k hk ((-1 : ℂ) ^ k * (σ * ε))).toRepresentation
    let Eσ : Representation ℂ SO (compactMiddleExteriorEigenspace (J := J) k hk c).toSubmodule :=
      (compactMiddleExteriorEigenspace (J := J) k hk c).toRepresentation
    Nonempty (Representation.Equiv
      (normalizerTensorRepresentation
        (E := (evenSignedSubsetEigenspace (ι := J) k hk ((-1 : ℂ) ^ k * (σ * ε))).toSubmodule)
        D ((μ₀).comp (N).subtype) (ϕ.comp wq))
      ((Representation.tprod (Eσ.comp pₗ) τ).comp (N).subtype)) := by
  intro ε c ϕ Eσ
  obtain ⟨T, hT⟩ := exists_typeDExteriorSpinCliffordTensorEquiv s hs k j p i
    (fun g ↦ hE g.val.2) ρ
  let a := typeDExteriorSpinHodgePhase k
  let t := (-1 : ℂ) ^ k * (σ * ε)
  have ht : t = σ * η := by
    change (-1 : ℂ) ^ k * (σ * ((-1 : ℂ) ^ k * η)) = σ * η
    calc
      _ = (((-1 : ℂ) * (-1 : ℂ)) ^ k) * (σ * η) := by rw [mul_pow]; ring
      _ = _ := by norm_num
  have hη₀ : η ≠ 0 := fun h ↦ by simp [h] at hη
  have hnonzero : a * η ≠ 0 := mul_ne_zero (typeDExteriorSpinHodgePhase_ne_zero k) hη₀
  have hscalar : c = (a * η) * t := by
    change a * σ = (a * η) * t
    rw [ht, show (a * η) * (σ * η) = (a * σ) * (η * η) by ring, hη, mul_one]
  let A := spinExteriorCoordinateMap hs j k ρ
  have hcomp (I : powersetCard J k) :
      powersetCard.compl (by omega : k + k = Fintype.card J) I =
        middleSubsetComplement k hk I := by
    apply Subtype.ext
    ext l
    simp only [middleSubsetComplement, powersetCard.coe_compl, Finset.mem_compl]
  have hH : ∀ I x, orthogonalHodgeSign (by omega : k + k = Fintype.card J) I • A I x =
      (a * η) • A (middleSubsetComplement k hk I) x := by
    intro I x
    simpa only [A, a, hcomp I] using
      spinExteriorCoordinateMap_hodgeSign hs j k ρ hk η hη hΩ I x
  let HT := typeDExteriorSpin_hodgeIntertwines (J := J) (F := F) (S := F)
    k hk A (a * η) hH T.toLinearMap hT
  exact ⟨typeDExteriorSpinMiddleNormalizerTensorEquiv (J := J) («N» := N) (F := F) (S := F)
    k hk p ((μ₀).comp (N).subtype) ((τ).comp (N).subtype)
    c t (a * η) hnonzero hscalar T HT⟩

end Langlands.RealCoveringGroups
