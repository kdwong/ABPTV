import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanNormalizerApplication
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteConverse
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalOddSpinTableMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinTableMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneTableMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinActualCover

/-! Complete unverified draft of the original Lemma 12.10.

All original groups, normalized roots, actual inducing occurrences, and
full Weyl actions are retained. See original-lemma1210-proof.md.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Matrix CliffordAlgebra Module
  Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

open DoubleCoverDifference

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LieRing.ofAssociativeRing
  tensorAddCommGroup directSumTensorAddCommGroup
  originalEvenExteriorFinite
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
attribute [local instance 50] originalOddSubmoduleGroup
open scoped SpecialOrthogonalCayley

local instance originalLemma1210RealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance originalLemma1210ScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
local instance originalLemma1210RealEndAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom
local instance originalLemma1210TensorGroup (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] : AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

local notation "SpinSpace[" index "]" => ExteriorAlgebra ℂ (Fin (Fintype.card index / 2) → ℂ)
local notation "HalfSpace[" index "," parity "," scalar "]" =>
  ↥(((typeBRightEvenCliffordExteriorEquiv («J» := index) parity)
    (normalizedCoordinateCliffordVolume
      (QuadraticMap.weightedSumSquares ℂ (fun _ : index ↦ ((-1 : ℝ) : ℂ)))
      (Pi.basisFun ℂ index))).eigenspace scalar)

private theorem originalLemma1210NegativeComplex_ortho {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    (QuadraticMap.weightedSumSquares ℂ (fun _ : Fin (n + 1) ↦ ((-1 : ℝ) : ℂ))).IsOrtho
      (Pi.basisFun ℂ (Fin (n + 1)) i) (Pi.basisFun ℂ (Fin (n + 1)) j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

section OriginalMatrixAssembly

open DoubleCoverDifference

variable {n : ℕ}

variable {EG HG EK HK EA HA G E L R : Type*}

variable [NormedAddCommGroup EG]

variable [NormedSpace ℝ EG]

variable [CompleteSpace EG]

variable [FiniteDimensional ℝ EG]

variable [TopologicalSpace HG]

variable {IG : ModelWithCorners ℝ EG HG}

variable [Group G]

variable [TopologicalSpace G]

variable [ChartedSpace HG G]

variable [LieGroup IG ∞ G]

variable [BoundarylessManifold IG G]

variable [T2Space G]

variable [Group E]

variable [TopologicalSpace E]

variable [IsTopologicalGroup E]

variable [T2Space E]

variable [NormedAddCommGroup EK]

variable [NormedSpace ℝ EK]

variable [FiniteDimensional ℝ EK]

variable [TopologicalSpace HK]

variable {IK : ModelWithCorners ℝ EK HK}

variable [NormedAddCommGroup EA]

variable [NormedSpace ℝ EA]

variable [CompleteSpace EA]

variable [TopologicalSpace HA]

variable {IA : ModelWithCorners ℝ EA HA}

variable [Group L]

variable [TopologicalSpace L]

variable [IsTopologicalGroup L]

variable [ConnectedSpace L]

variable [T2Space L]

variable [Group R]

variable [TopologicalSpace R]

variable [IsTopologicalGroup R]

variable [ConnectedSpace R]

variable [T2Space R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "VL" => Unit ⊕ Fin (Fintype.card J - 2)
local notation "VR" => Fin (Fintype.card J - 2)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

local instance originalLemma1210TangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalLemma1210Regularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalLemma1210MatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable (C : AlgebraicDoubleCover G E)

variable (θ : MulAut G)

variable (hs : ContMDiff IG IG ∞ θ)

variable (hi : ContMDiff IG IG ∞ θ.symm)

variable (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]

variable [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]

variable [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]

variable [CompactSpace (C.preimage (cartanFixedSubgroup θ))]

variable [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]

variable [ChartedSpace HA (borelThetaIntersection θ B)]

variable [LieGroup IA ∞ (borelThetaIntersection θ B)]

variable [IsKilling ℝ (GroupLieAlgebra IG G)]

variable [IsKilling ℝ (typeB (Fin (n + 1)) ℝ)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))

variable [a.IsCartanSubalgebra]

variable [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)

variable (hpL : IsCoveringMap (CL.proj : L → _))

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

variable (hpR : IsCoveringMap (CR.proj : R → _))

variable (e : L × R ≃ₜ* (C.preimage (cartanFixedSubgroup θ)))

local notation "Pc" => ↥(fiberProduct (G := ↥Ds)
  (doubleCoverPullback (H := ↥Ds) CL
    ((specialOrthogonalFixExtraLine («J» := J)).comp (Ds).subtype))
  (preimageCover CR Ds))

variable (m : (C.preimage (compactCartanIntersection θ B)) ≃*
  ↥(fiberProduct
    (G := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)
    (doubleCoverPullback
      (H := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range) CL
      ((specialOrthogonalFixExtraLine («J» := Fin (n + 1))).comp
      (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range.subtype))
    (preimageCover CR (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)))

variable (hm : ∀ y : C.preimage (compactCartanIntersection θ B),
  ((m y).val.1.val.2, (m y).val.2.val) = e.symm (coveredCartanInclusion hR y))

variable (hmz : m (preimageCover C (compactCartanIntersection θ B)).z =
  typeBSpinCartanDiagonal CL CR)

variable (α₀ : a.root)

variable (hms : m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR)


variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))

variable (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)

variable (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))


local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J



local notation "Np" => (orthogonalProductSplitNormalizer
  (Function.Embedding.inr : J ↪ T)).comap (CL.proj.prodMap CR.proj)
local notation "wp" => typeBSpinProductWeylAction CL CR

/-- The full signed Weyl identification is determined by its action on
the literal original normalizer representatives. -/
theorem typeBOriginalSignedWeylEquiv_eq
    (d₁ d₂ : Ñ ≃* Np) (u₁ u₂ : Ñ ⧸ D̃ ≃* SignedPermutation J)
    (hd₁ : ∀ g : Ñ, (d₁ g).val = e.symm ⟨g.val, g.property.1⟩)
    (hd₂ : ∀ g : Ñ, (d₂ g).val = e.symm ⟨g.val, g.property.1⟩)
    (hu₁ : ∀ g : Ñ, u₁ (QuotientGroup.mk g) = wp (d₁ g))
    (hu₂ : ∀ g : Ñ, u₂ (QuotientGroup.mk g) = wp (d₂ g)) : u₁ = u₂ := by
  have hd (g : Ñ) : d₁ g = d₂ g := Subtype.ext ((hd₁ g).trans (hd₂ g).symm)
  apply MulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  exact (hu₁ g).trans ((congrArg wp (hd g)).trans (hu₂ g).symm)

include hR hpL hpR hm hmz hms hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 14000000 in
/-- Lemma 12.10 on the original groups in matrix coordinates: all genuine
pseudospherical inducing types and their unique extensions, exhaustion of
every genuine petite compact type with a nonzero original inducing map,
the full converse, and every odd and even Table 6 Weyl multiplicity.
All table rows use the same full signed Weyl comparison `uNorm`.

-/
theorem typeBOriginal_lemma1210_of_matrix_coordinates
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d₀ (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu₀ : ∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hblock : ∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2))
    (hA : ∀ g : G, g ∈ A₀ ↔
      (F g : Mat) ∈ orthogonalSplitCartanMatrices (Function.Embedding.inr : J ↪ T))
    (hdir : ∀ t : J → ℝ, ∃ g : A₀,
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal Function.Embedding.inr t)
    (dNorm : Ñ ≃* Np) (uNorm : Ñ ⧸ D̃ ≃* SignedPermutation J)
    (hdNorm : ∀ g : Ñ, (dNorm g).val = e.symm ⟨g.val, g.property.1⟩)
    (huNorm : ∀ g : Ñ, uNorm (QuotientGroup.mk g) = wp (dNorm g)) :
    (
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (σ : Representation ℂ (CR.preimage Ds) δ)
          (hiσ : Representation.IsIrreducible σ) (hgσ : (preimageCover CR Ds).IsGenuine σ)
          (μR : Representation ℂ R δ)
          (hsR : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μR),
          σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          μR.comp (CR.preimage Ds).subtype = σ ∧ CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ
            (label (Quotient.mk _ ⟨FDRep.of σ, hiσ, hgσ⟩)) 0 μR ∧
          (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv μR
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧
            Nonempty (Representation.Equiv μR
              ((evenCliffordVolumeAction Q꜀ b꜀ originalLemma1210NegativeComplex_ortho
                (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
                (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          let «μ» := μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
          ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
            «μ».comp (coveredCartanInclusion hR) = δ.ρ ∧
            (preimageCover C K₀).IsGenuine «μ» ∧ Representation.IsIrreducible «μ» ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
              (compactRootVectors hR) (1 / 2) ∧
            ∀ (ν : Representation ℂ K̃ δ)
              (hsν : IsSmoothFiniteRepresentation (I := IK) inferInstance ν),
              ν.comp (coveredCartanInclusion hR) = δ.ρ →
              HasRepresentationLevelAtMost (I := IK) inferInstance ν hsν
                (compactRootVectors hR) (1 / 2) → ν = «μ»
    )
    ∧
    (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ)
    (τ : FDRep ℂ K̃) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (hgτ : (preimageCover C K₀).IsGenuine τ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (compactRootVectors hR) 2)
    (f : IntertwiningMap (τ.ρ.comp (coveredCartanInclusion hR)) δ.ρ) (hf : f ≠ 0),
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (δR : Representation ℂ (CR.preimage Ds) δ),
      Representation.IsIrreducible δR ∧ (preimageCover CR Ds).IsGenuine δR ∧
      δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
      ∃ (μ₀ : Representation ℂ R δ),
        μ₀.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μ₀ ∧ Representation.IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel CR hpR μ₀ (1 / 2) ∧
        HasTypeBOriginalRightSpinRow (n := n) ER.toMulEquiv μ₀ ∧
        ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), Representation.IsIrreducible ρ.ρ ∧ Representation.IsIrreducible σ.ρ ∧
          ∃ (hρ : IsSmoothFiniteRepresentation
              (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule
                (LieAlgebra.Orthogonal.so (Fin (n + 2)) ℝ)))) inferInstance ρ.ρ)
            (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ),
            let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
              (σ.ρ.comp (MonoidHom.snd L R))
            Nonempty (Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom)) ∧
            ρ.ρ CL.z = 1 ∧ CR.IsGenuine σ.ρ ∧
            ((ρ.ρ = 1 ∧
              Nonempty (Representation.Equiv ρ.ρ (Representation.trivial ℂ L ℂ)) ∧
              ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
                HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ.ρ) ∨
             (ρ.ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ ∧
               HasTypeBOriginalRightSpinRow (n := n) ER.toMulEquiv σ.ρ)) ∧
            (ρ.ρ = 1 → Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
              (σ.ρ.comp (MonoidHom.snd L R))))
    )
    ∧
    (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
      (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
      ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
        (hiδR : Representation.IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
        δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
        ∃ μR : Representation ℂ R δ,
          μR.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2), ∃ ν : FDRep ℂ R,
            IsTypeBRightCompactPetite CR hpR ν.ρ ∧
            HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (hν : IsTypeBRightCompactPetite CR hpR ν.ρ)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            let «μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ
            Representation.IsIrreducible «μ» ∧ (preimageCover C K₀).IsGenuine «μ» ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
                HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap («μ».comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0) ∧
          (∀ (ρ : FDRep ℂ L) (σ : FDRep ℂ R)
            (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ)
            (hσ : HasTypeBOriginalRightSpinRow (n := n) ER.toMulEquiv σ.ρ),
            let «μ» := (Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
            Representation.IsIrreducible «μ» ∧ (preimageCover C K₀).IsGenuine «μ» ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
                HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap («μ».comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0)
    )
    ∧
    (
    ∀ ho : Odd (Fintype.card J),
    let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom ER.toMulEquiv)
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
          (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
          (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
          μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
          CR.IsGenuine μR ∧ HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          (preimageCover C K₀).IsGenuine μ₀ ∧
          HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
            (compactRootVectors hR) (1 / 2) ∧
          Nonempty (Representation.Equiv μ₀
            (typeBOriginalRightCompactPullback e.toMulEquiv spin)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation («μ» := μ₀) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] SpinSpace[J]))
              («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin 0) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          (∀ (k : ℕ) (hk : 0 < k) (hk' : 2 * k < Fintype.card J),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] SpinSpace[J]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k) hres)
              (((signedSubsetRepresentation («ι» := J) k).prod
                (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp
                  uNorm.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] SpinSpace[J])) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k), f ≠ 0) ∧
          (∀ (m : ℕ) (hmiddle : Fintype.card J = 2 * m + 1) (a : ℂ)
            (ha : a * a = (-1 : ℂ)^(m + 1)),
            let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
              have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
              omega
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation
                (V := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] SpinSpace[J])
                («μ» := typeBOriginalMiddleProductCompact
                CL e.toMulEquiv spin (m + 1) hk a) hres)
              ((signedSubsetRepresentation («ι» := J) (m + 1)).comp uNorm.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity
              (V := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] SpinSpace[J])
              (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalMiddleProductCompact CL e.toMulEquiv spin (m + 1) hk a), f ≠ 0) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation
                («μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
              ((typeATwoRowFDRep n k).ρ.comp
                (SemidirectProduct.rightHom.comp uNorm.toMonoidHom))) ∧
            ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0)
    )
    ∧
    (
    ∀ heven : Even (n + 1),
    let heSpin : Even (Fintype.card J) := by
        change Even (Fintype.card (Fin (n + 1)))
        simpa only [Fintype.card_fin] using heven
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      (∀ b₀ : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
        (hiσ : Representation.IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
        label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b₀ ∧
        IsPseudosphericalMType hR
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
        (preimageCover C M₀).IsGenuine
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom))) ∧
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
          (hiδR : Representation.IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
          δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩)
          let «γ» := typeBSpinLabelSign b₀
          ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
            (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
            (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
            μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
            μR.comp (CR.preimage Ds).subtype = δR ∧
            CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
            HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
            HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ 0 μR ∧
            (preimageCover C K₀).IsGenuine μ₀ ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
              (compactRootVectors hR) (1 / 2) ∧
            Nonempty (Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv
              (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin «γ»))) ∧
            HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ 0
              (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin «γ») ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation («μ» := μ₀) hres)
              (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,«γ»]))
              («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv
                (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin «γ») 0) hres)
              (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
            Subsingleton (CompactMultiplicity
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,-«γ»])) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv
                (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (-«γ»)) 0)) ∧
            (∀ (k : ℕ) (hk₀ : 0 < k) (hk : 2 * k ≤ Fintype.card J),
              let b₁ := typeBSpinLabelParityShift heven b₀ k
              let b₂ := typeBSpinLabelParityShift heven b₀ (k + 1)
              let S₁ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (typeBSpinLabelSign b₁)
              let S₂ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (typeBSpinLabelSign b₂)
              HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₁ 0 S₁ ∧
              HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₂ 0 S₂ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₁]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k) hres)
                ((signedSubsetRepresentation («ι» := J) k).comp uNorm.toMonoidHom)) ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₂]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k) hres)
                ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp
                  uNorm.toMonoidHom)) ∧
              (∃ f : CompactMultiplicity
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₁]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k), f ≠ 0) ∧
              ∃ f : CompactMultiplicity
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₂]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k), f ≠ 0) ∧
            (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
              (hν : IsTypeBRightCompactPetite CR hpR ν.ρ)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin «γ») k ν.ρ),
              HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ k ν.ρ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation
                («μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
                ((typeATwoRowFDRep n k).ρ.comp
                  (SemidirectProduct.rightHom.comp uNorm.toMonoidHom))) ∧
              ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0) ∧
            (∀ (k : ℕ) (ν : FDRep ℂ R)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (-«γ»)) k ν.ρ),
              Subsingleton (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ)))
    ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
      (ER := ER) (hzER := hzER) (hxER := hxER)
      hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  · intro δ hps hgδ τ hiτ hsτ hgτ hlevel f hf
    letI : Representation.IsIrreducible τ.ρ := hiτ
    exact exists_typeBOriginalGenuinePetite_exhaustion_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
      (ER := ER) (hzER := hzER) (hxER := hxER)
      hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he δ hps hgδ τ hsτ hgτ hlevel f hf
  · exact exists_typeBOriginalGenuinePetite_converse_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
      (ER := ER) (hzER := hzER) (hxER := hxER)
      hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hA hdir
  · intro ho
    obtain ⟨u', ⟨d', hd', hu'⟩, H⟩ := exists_typeBOriginalOddSpinTableMultiplicities_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
      (ER := ER) (hzER := hzER) (hxER := hxER)
      hn ho hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hA hdir
    have heq := typeBOriginalSignedWeylEquiv_eq
      (C := C) (θ := θ) (B := B) (CL := CL) (CR := CR) (e := e)
      d' dNorm u' uNorm hd' hdNorm hu' huNorm
    simpa only [heq] using H
  · intro heven
    obtain ⟨Ξ, label, u', ⟨d', hd', hu'⟩, H⟩ := exists_typeBOriginalEvenSpinTableMultiplicities_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
      (ER := ER) (hzER := hzER) (hxER := hxER)
      hn heven hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hA hdir
    have heq := typeBOriginalSignedWeylEquiv_eq
      (C := C) (θ := θ) (B := B) (CL := CL) (CR := CR) (e := e)
      d' dNorm u' uNorm hd' hdNorm hu' huNorm
    exact ⟨Ξ, label, by simpa only [heq] using H⟩

end OriginalMatrixAssembly

end Langlands.RealCoveringGroups
