import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalInducingExtensionLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredCompactGenuineness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanNormalizerApplication
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneTableMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinActualCover
/-! Complete unverified draft of the original Lemma 12.10. All original groups, normalized roots, actual inducing occurrences, and full Weyl actions are retained. See original-lemma1210-proof.md. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Matrix CliffordAlgebra Module
  Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
open DoubleCoverDifference
set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing tensorAddCommGroup directSumTensorAddCommGroup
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
local notation "HalfSpace[" index "," parity "," scalar "]" =>
  ↥(((typeBRightEvenCliffordExteriorEquiv («J» := index) parity) (normalizedCoordinateCliffordVolume
      (QuadraticMap.weightedSumSquares ℂ (fun _ : index ↦ ((-1 : ℝ) : ℂ)))
      (Pi.basisFun ℂ index))).eigenspace scalar)
section ProductEquivalence
variable {L R K U : Type*} [Group L] [Group R] [Group K] [AddCommGroup U] [Module ℂ U] (e : L × R ≃*
  K)
set_option backward.isDefEq.respectTransparency false in
/-- A compact equivalence on the covering product identifies the original representation with the pullback to the original group. -/
def compactRepresentationEquiv_of_product {X : Type*} [AddCommGroup X] [Module ℂ X]
    (μ : Representation ℂ K U) {π : Representation ℂ (L × R) X}
    (eμ : Representation.Equiv (μ.comp e.toMonoidHom) π) :
    μ.Equiv (π.comp e.symm.toMonoidHom) := by
  refine Representation.Equiv.mk eμ.toLinearEquiv (fun k ↦ ?_)
  have hk := eμ.isIntertwining' (e.symm k)
  change eμ.toLinearMap.comp (μ (e (e.symm k))) = _ at hk; rwa [e.apply_symm_apply] at hk
end ProductEquivalence
section OriginalMatrixAssembly
variable {n : ℕ} {EG HG EK HK EA HA G E L R : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G]
  [T2Space G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [NormedAddCommGroup
  EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK
  HK} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA] [TopologicalSpace HA] {IA :
  ModelWithCorners ℝ EA HA} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L]
  [T2Space L] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local instance originalLemma1210TangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalLemma1210Regularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalLemma1210MatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
variable (C : AlgebraicDoubleCover G E) (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG
  IG ∞ θ.symm) (B : Subgroup G)
local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ
variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))] [LieGroup IK ∞ (C.preimage
  (cartanFixedSubgroup θ))] [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))] [ConnectedSpace (C.preimage
  (cartanFixedSubgroup θ))] [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞
  (borelThetaIntersection θ B)] [IsKilling ℝ (GroupLieAlgebra IG G)] [IsKilling ℝ (typeB (Fin (n +
  1)) ℝ)] (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ
  a (GroupLieAlgebra IG G)] (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))
  (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ))) (hR : IsNormalizedRootFamily (IG := IG)
  («IK» := IK) («IA» := IA) C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ
  rot) (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ) L) (hpL :
  IsCoveringMap (CL.proj : L → _)) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n
  + 1)) ℝ) R) (hpR : IsCoveringMap (CR.proj : R → _)) (e : L × R ≃ₜ* (C.preimage
  (cartanFixedSubgroup θ)))
local notation "Pc" => ↥(fiberProduct (G := ↥Ds) (doubleCoverPullback (H := ↥Ds) CL
    ((specialOrthogonalFixExtraLine («J» := J)).comp (Ds).subtype))
  (preimageCover CR Ds))
variable (m : (C.preimage (compactCartanIntersection θ B)) ≃* (↥(fiberProduct (G :=
  ↥((diagonalSignsToSpecialOrthogonal («ι» := (Fin (n + 1)))).range)) (doubleCoverPullback (H :=
  ↥((diagonalSignsToSpecialOrthogonal («ι» := (Fin (n + 1)))).range)) CL
  ((specialOrthogonalFixExtraLine («J» := (Fin (n + 1)))).comp ((diagonalSignsToSpecialOrthogonal
  («ι» := (Fin (n + 1)))).range).subtype)) (preimageCover CR ((diagonalSignsToSpecialOrthogonal («ι»
  := (Fin (n + 1)))).range))))) (hm : ∀ y : C.preimage (compactCartanIntersection θ B), ((m
  y).val.1.val.2, (m y).val.2.val) = e.symm (coveredCartanInclusion hR y)) (hmz : m (preimageCover C
  (compactCartanIntersection θ B)).z = typeBSpinCartanDiagonal CL CR) (α₀ : a.root) (hms : m
  (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR) [TopologicalSpace (CliffordAlgebra
  (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ
  (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))] (ER : R
  ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) (hzER : (ER
  CR.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) =
  -1) (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv' (spinVectorAction
  (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ ((Fin
  (n + 1)) → ℝ)))
local notation "Np" => (orthogonalProductSplitNormalizer
  (Function.Embedding.inr : J ↪ T)).comap (CL.proj.prodMap CR.proj)
local notation "wp" => typeBSpinProductWeylAction CL CR
/-- The full signed Weyl identification is determined by its action on the literal original normalizer representatives. -/
theorem typeBOriginalSignedWeylEquiv_eq (d₁ d₂ : Ñ ≃* Np) (u₁ u₂ : Ñ ⧸ D̃ ≃* SignedPermutation J)
    (hd₁ : ∀ g : Ñ, (d₁ g).val = e.symm ⟨g.val, g.property.1⟩)
    (hd₂ : ∀ g : Ñ, (d₂ g).val = e.symm ⟨g.val, g.property.1⟩)
    (hu₁ : ∀ g : Ñ, u₁ (QuotientGroup.mk g) = wp (d₁ g))
    (hu₂ : ∀ g : Ñ, u₂ (QuotientGroup.mk g) = wp (d₂ g)) : u₁ = u₂ := by
  apply MulEquiv.ext; rintro ⟨g⟩
  exact (hu₁ g).trans ((congrArg wp (Subtype.ext ((hd₁ g).trans (hd₂ g).symm))).trans (hu₂ g).symm)
section OddTable
attribute [local instance] originalOddRealModule originalOddScalarTower originalOddSubmoduleGroup
/-- All odd-dimensional multiplicities and occurrences for a fixed full signed Weyl identification. Deliberately unmarked: the assertion of the following theorem. -/
abbrev OriginalTypeBOddSpinTable (ho : Odd (Fintype.card J))
    (u : Ñ ⧸ D̃ ≃* SignedPermutation J) : Prop :=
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
      HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
      Nonempty (Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv spin)) ∧
      Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ₀) hres)
        (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
      Nonempty (Representation.Equiv (compactMultiplicityRepresentation
          (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin 0) hres)
        (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
      (∀ (k : ℕ) (hk : 0 < k) (hk' : 2 * k < Fintype.card J), Nonempty (Representation.Equiv
          (compactMultiplicityRepresentation
            (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k) hres)
          (((signedSubsetRepresentation («ι» := J) k).prod
            (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp u.toMonoidHom)) ∧
        ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
          (typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k), f ≠ 0) ∧
      (∀ (m : ℕ) (hmiddle : Fintype.card J = 2 * m + 1) (a : ℂ) (ha : a * a = (-1 : ℂ)^(m + 1)),
        let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
          have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
          omega
        Nonempty (Representation.Equiv
          (compactMultiplicityRepresentation (μ := typeBOriginalMiddleProductCompact
            CL e.toMulEquiv spin (m + 1) hk a) hres)
          ((signedSubsetRepresentation («ι» := J) (m + 1)).comp u.toMonoidHom)) ∧
        ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
          (typeBOriginalMiddleProductCompact CL e.toMulEquiv spin (m + 1) hk a), f ≠ 0) ∧
      (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
        (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
        Nonempty (Representation.Equiv (compactMultiplicityRepresentation
            (μ := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
          ((typeATwoRowFDRep n k).ρ.comp (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
        ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
          (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0)
include hR hpL hpR hm hmz hms hzER hxER in
/-- All odd-dimensional Table 6 multiplicities and nonzero occurrences on the literal original groups, with the original signed Weyl quotient. The normalizer comparison and the canonical spin target are constructed. -/
theorem exists_typeBOriginalOddSpinTableMultiplicities_of_matrix_coordinates
    (hn : 1 ≤ n) (ho : Odd (Fintype.card J)) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F) (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) (x : a ≃ₗ[ℝ] (J → ℝ))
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
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal Function.Embedding.inr t) :
    let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom ER.toMulEquiv)
    ∃ u : Ñ ⧸ D̃ ≃* SignedPermutation J, (∃ d : Ñ ≃* (orthogonalProductSplitNormalizer
          (Function.Embedding.inr : J ↪ T)).comap (CL.proj.prodMap CR.proj),
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        ∀ g : Ñ, u (QuotientGroup.mk g) = typeBSpinProductWeylAction CL CR (d g)) ∧
      OriginalTypeBOddSpinTable (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (ER := ER) ho u := by
  intro spin
  obtain ⟨d, u, m', hd, hker, hu, hm'⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerComparison_general CL CR C A₀ K₀ F hA hdir c
      e.toMulEquiv hblock he
  obtain ⟨Ξ, label, H⟩ := exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  refine ⟨u, ⟨d, hd, hu⟩, ?_⟩
  intro δ hps hgδ; letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    hweightR, hoddR, hevenR, hcanonicalR⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  let μ₀ := typeBOriginalRightCompactPullback e.toMulEquiv μR
  obtain ⟨hs₀, hres, hg₀, hi₀, hhalf₀, hunique₀⟩ := hcanonicalR; obtain ⟨TR⟩ := hoddR ho
  let T₀ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv spin) :=
    Representation.Equiv.mk TR.toLinearEquiv fun k ↦
      TR.toIntertwiningMap.isIntertwining' (e.symm k).2
  let Tμ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv μR) :=
    Representation.Equiv.refl μ₀
  refine ⟨μR, μ₀, hs₀, hres, rfl, hgR, hhalfR, hg₀, hhalf₀, ⟨T₀⟩,
    ⟨typeBOriginalCanonicalMultiplicityEquiv (C.preimage A₀) K̃ δ.ρ μ₀ hres⟩,
    ⟨typeBOriginalOddDegreeZeroMultiplicityEquiv
      (C := C) (A := A₀) (K := K₀) (CL := CL) (e := e.toMulEquiv)
      (ER := ER.toMulEquiv) (ho := ho) (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (T₀ := T₀)⟩,
    ?_, ?_, ?_⟩
  · intro k hk hk'
    exact ⟨⟨typeBOriginalOddExteriorMultiplicityEquiv
      (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (e := e.toMulEquiv)
      (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
      (ER := ER.toMulEquiv) (hxER := hxER) (ho := ho)
      (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (T₀ := T₀) k hk hk'⟩,
      typeBOriginalOddExterior_occurs
        (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (e := e.toMulEquiv)
        (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
        (ER := ER.toMulEquiv) (hxER := hxER) (ho := ho)
        (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (T₀ := T₀) k hk hk'⟩
  · intro r hr z hz hk
    exact ⟨⟨typeBOriginalOddMiddleMultiplicityEquiv
      (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (e := e.toMulEquiv)
      (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
      (ER := ER.toMulEquiv) (hxER := hxER) (ho := ho)
      (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (T₀ := T₀) r hr z hz⟩,
      typeBOriginalOddMiddle_occurs
        (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (e := e.toMulEquiv)
        (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
        (ER := ER.toMulEquiv) (hxER := hxER) (ho := ho)
        (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (T₀ := T₀) r hr z hz⟩
  · intro k hk ν a
    exact ⟨⟨typeBOriginalRightTwoRowMultiplicityEquiv
      (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (e := e.toMulEquiv)
      (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
      (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (μR := μR) (T₀ := Tμ) k ν.ρ a⟩,
      typeBOriginalRightTwoRow_occurs
        (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (e := e.toMulEquiv)
        (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
        (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) (μR := μR) (T₀ := Tμ) k hk ν.ρ a⟩
end OddTable
open scoped MonoidAlgebra
section EvenTable
attribute [local instance] originalEvenRealModule originalEvenScalarTower
  originalEvenRealEndAlgebra originalEvenExteriorFinite originalEvenTensorGroup
local notation "HS[" h "," ε "]" => HalfSpace[J,h,ε]
/-- All labelled even-dimensional multiplicities and occurrences for fixed paired coordinates and a full signed Weyl identification. Deliberately unmarked: the assertion of the following theorem. -/
abbrev OriginalTypeBEvenSpinRows (heven : Even (n + 1)) (Ξ : TypeBRightCompactRowCoordinates CR hpR)
    (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n)
    (u : Ñ ⧸ D̃ ≃* SignedPermutation J) : Prop :=
  let heSpin : Even (Fintype.card J) := by simpa using heven
  (∀ b₀ : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
    (hiσ : IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
    label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b₀ ∧
    IsPseudosphericalMType hR (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
    (preimageCover C M₀).IsGenuine (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom))) ∧
  ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
    ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
      (hiδR : IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
      δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
      let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩); let γ := typeBSpinLabelSign b₀
      ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
        (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
        (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
        μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
        μR.comp (CR.preimage Ds).subtype = δR ∧
        CR.IsGenuine μR ∧ IsIrreducible μR ∧
        HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
        HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ 0 μR ∧
        (preimageCover C K₀).IsGenuine μ₀ ∧
        HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
          (compactRootVectors hR) (1 / 2) ∧
        Nonempty (Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv
          (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ))) ∧
        HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ 0
          (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ) ∧
        Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ₀) hres)
          (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
        Nonempty (Representation.Equiv (compactMultiplicityRepresentation
          (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HS[heSpin,γ]))
          (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv
            (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ) 0) hres)
          (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
        Subsingleton (CompactMultiplicity
          (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HS[heSpin,-γ])) (C.preimage A₀) K̃ δ.ρ
          (typeBOriginalExteriorProductCompact CL e.toMulEquiv
            (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (-γ)) 0)) ∧
        (∀ (k : ℕ) (hk₀ : 0 < k) (hk : 2 * k ≤ Fintype.card J),
          let b₁ := typeBSpinLabelParityShift heven b₀ k
          let b₂ := typeBSpinLabelParityShift heven b₀ (k + 1)
          let S₁ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin
            (typeBSpinLabelSign b₁)
          let S₂ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin
            (typeBSpinLabelSign b₂)
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₁ 0 S₁ ∧
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₂ 0 S₂ ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation
            (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₁]))
            (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k) hres)
            ((signedSubsetRepresentation («ι» := J) k).comp u.toMonoidHom)) ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation
            (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₂]))
            (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k) hres)
            ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp u.toMonoidHom)) ∧
          (∃ f : CompactMultiplicity (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₁]))
            (C.preimage A₀) K̃ δ.ρ
            (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k), f ≠ 0) ∧
          ∃ f : CompactMultiplicity (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₂]))
            (C.preimage A₀) K̃ δ.ρ
            (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k), f ≠ 0) ∧
        (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
          (hν : IsTypeBRightCompactPetite CR hpR ν.ρ)
          (a : HasTypeBRightCompactTwoRowRestriction CR
            (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ) k ν.ρ),
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ k ν.ρ ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation
            (μ := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
            ((typeATwoRowFDRep n k).ρ.comp (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
          ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
            (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0) ∧
        (∀ (k : ℕ) (ν : FDRep ℂ R) (a : HasTypeBRightCompactTwoRowRestriction CR
            (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (-γ)) k ν.ρ),
          Subsingleton (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
            (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ)))
include hR hpL hpR hm hmz hms hzER hxER in
/-- Both inducing labels, both exterior parities and the full original Weyl multiplicities of Table 6 in even right dimension. The maximal right Hodge contribution, degree-zero boundary and all opposite-label zero assertions are included. The canonical target and actual quotient comparisons are constructed on the original groups. -/
theorem exists_typeBOriginalEvenSpinTableMultiplicities_of_matrix_coordinates
    (hn : 1 ≤ n) (heven : Even (n + 1)) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F) (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) (x : a ≃ₗ[ℝ] (J → ℝ))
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
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal Function.Embedding.inr t) :
    let heSpin : Even (Fintype.card J) := by simpa using heven
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n)
      (u : Ñ ⧸ D̃ ≃* SignedPermutation J),
      (∃ d : Ñ ≃* (orthogonalProductSplitNormalizer
          (Function.Embedding.inr : J ↪ T)).comap (CL.proj.prodMap CR.proj),
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        ∀ g : Ñ, u (QuotientGroup.mk g) = typeBSpinProductWeylAction CL CR (d g)) ∧
      OriginalTypeBEvenSpinRows (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (ER := ER) (m := m) heven Ξ label u := by
  intro heSpin
  obtain ⟨d, u, m', hd, hker, hu, hm'⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerComparison_general CL CR C A₀ K₀ F hA hdir c
      e.toMulEquiv hblock he
  obtain ⟨Ξ, oldLabel, H⟩ := exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  obtain ⟨label, center, hcprod, hcχ⟩ :=
    exists_typeBRightCompactCartanClassLabels CR hpR ER hzER hxER Ξ
  have hcases := typeBOriginalInducing_projected_root_cases
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (CR := CR) (e := e)
    hn ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  refine ⟨Ξ, label, u, ⟨d, hd, hu⟩,
    typeBOriginalInducing_every_spin_label C θ hs hi B a φ rot hR CL hpL CR hpR
      e hcases m hm hmz α₀ hms hn label, ?_⟩
  intro δ hps hgδ; letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    oldWeight, hoddR, hevenR, hcanonicalR⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR; letI : IsIrreducible μR := hiR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  letI : Nontrivial μR.asModule := IsSimpleModule.nontrivial ℂ[R] _
  letI : Nontrivial δ := μR.asModuleEquiv.symm.toEquiv.nontrivial
  let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩); let γ := typeBSpinLabelSign b₀
  let S₀ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ
  have hchar (H' : Even (n + 1)) (v : δ) : μR ((Finset.univ : Finset (Fin ((n + 1) / 2))).toList.map
        (fun i ↦ typeACoveredCompactPlaneRotation CR hpR (Ξ.e i) Real.pi)).prod v =
          ((-Complex.I)^((n + 1) / 2) * γ) • v := by
    rw [← hcprod H']
    exact (LinearMap.congr_fun (DFunLike.congr_fun hresR (center H').val) v).trans
      (hcχ (FDRep.of δR) hiδR hgδR H' v)
  obtain ⟨TR⟩ := typeBRight_halfLevel_equiv_labelled_halfSpin
    CR hpR ER hzER hxER Ξ heSpin μR hgR hhalfR γ (LinearMap.ext (hchar heven))
  obtain ⟨ν₀, hν₀, a₀⟩ := exists_typeBRightCompactTwoRow_petite
    CR hpR ER hzER hxER hn μR hgR hhalfR 0 (Nat.zero_le _)
  have hwR := (typeBRightCompactTwoRow_highestWeights CR hpR ER hzER hxER hn Ξ
    μR hgR hhalfR b₀ hchar 0 (Nat.zero_le _) ν₀ hν₀ a₀).1
  let μ₀ := typeBOriginalRightCompactPullback e.toMulEquiv μR
  obtain ⟨hs₀, hres, hg₀, hi₀, hhalf₀, hunique₀⟩ := hcanonicalR
  let T₀ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv S₀) :=
    Representation.Equiv.mk TR.toLinearEquiv fun k ↦
      TR.toIntertwiningMap.isIntertwining' (e.symm k).2
  let Tμ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv μR) :=
    Representation.Equiv.refl μ₀
  let qR := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  have hqR : Function.Surjective qR := (typeBSpinCartanRight_surjective CL CR).comp m.surjective
  have hqRval (z : M̃) : (e.symm (coveredCartanInclusion hR z)).2 = (qR z : R) :=
    (congrArg Prod.snd (hm z)).symm
  have hneq : -γ ≠ γ := by
    cases hb : b₀.val <;> norm_num [γ, typeBSpinLabelSign, hb]
  refine ⟨δR, hiδR, hgδR, hδR, μR, μ₀, hs₀, hres, rfl, hresR, hgR, hiR,
    hhalfR, hwR, hg₀, hhalf₀, ⟨T₀⟩,
    typeBRightEvenCompactHalfSpin_highestWeight CR hpR ER hzER hxER hn Ξ heSpin b₀,
    ⟨typeBOriginalCanonicalMultiplicityEquiv (C.preimage A₀) K̃ δ.ρ μ₀ hres⟩,
    ⟨typeBOriginalEvenDegreeZeroMultiplicityEquiv
      (C := C) (A := A₀) (K := K₀) (CL := CL) (e := e.toMulEquiv)
      (ER := ER) (he := heSpin) (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) («γ» := γ) (T₀ := T₀)⟩,
    typeBOriginalEvenDegreeZero_nonoccurrence
      (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (hpR := hpR)
      (ER := ER) (hxER := hxER) (Ξ := Ξ) (he := heSpin) (e := e.toMulEquiv)
      (qR := qR) (hqR := hqR) (hqRval := hqRval) (c := (center heven).val)
      (hc := hcprod heven) (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) («γ» := γ) (T₀ := T₀)
      (-γ) hneq, ?_, ?_, ?_⟩
  · intro k hk₀ hk b₁ b₂ S₁ S₂
    have hp₁ : (-1 : ℂ)^k * typeBSpinLabelSign b₁ = γ := by
      rw [typeBSpinLabelParityShift_sign, ← mul_assoc, ← mul_pow]; norm_num
      rfl
    have hp₂ : (-1 : ℂ)^(k - 1) * typeBSpinLabelSign b₂ = γ := by
      rw [typeBSpinLabelParityShift_sign]
      have hdegree : k + 1 = (k - 1) + 2 := by omega
      rw [hdegree, pow_add]
      have hs : (-1 : ℂ)^(k - 1) * (-1 : ℂ)^(k - 1) = 1 := by rw [← mul_pow]; norm_num
      simp only [pow_two, neg_mul_neg, one_mul, mul_one, ← mul_assoc, hs]
      rfl
    exact ⟨typeBRightEvenCompactHalfSpin_highestWeight CR hpR ER hzER hxER hn Ξ heSpin b₁,
      typeBRightEvenCompactHalfSpin_highestWeight CR hpR ER hzER hxER hn Ξ heSpin b₂,
      ⟨typeBOriginalEvenExterior_equalParityMultiplicity
        C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu ER.toMulEquiv hxER heSpin δ.ρ μ₀ hres
        γ T₀ _ (typeBSpinLabelSign_sq b₁) k hk hp₁⟩,
      ⟨typeBOriginalEvenExterior_oppositeParityMultiplicity
        C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu ER.toMulEquiv hxER heSpin δ.ρ μ₀ hres
        γ T₀ _ (typeBSpinLabelSign_sq b₂) k hk₀ hk hp₂⟩,
      typeBOriginalEvenExterior_occurs
        C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu ER.toMulEquiv hxER heSpin δ.ρ μ₀ hres
        γ T₀ _ (typeBSpinLabelSign_sq b₁) k hk₀ hk (Or.inl hp₁),
      typeBOriginalEvenExterior_occurs
        C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu ER.toMulEquiv hxER heSpin δ.ρ μ₀ hres
        γ T₀ _ (typeBSpinLabelSign_sq b₂) k hk₀ hk (Or.inr hp₂)⟩
  · intro k hk ν hν a; have aR := typeBRightCompactTwoRow_change_base CR μR S₀ TR k ν.ρ a
    exact ⟨(typeBRightCompactTwoRow_highestWeights CR hpR ER hzER hxER hn Ξ
        μR hgR hhalfR b₀ hchar k hk ν.ρ hν aR).2,
      ⟨typeBOriginalRightTwoRowMultiplicityEquiv C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu
        δ.ρ μ₀ hres μR Tμ k ν.ρ aR⟩,
      typeBOriginalRightTwoRow_occurs C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu
        δ.ρ μ₀ hres μR Tμ k hk ν.ρ aR⟩
  · intro k ν a
    exact typeBOriginalEvenTwoRow_nonoccurrence (C := C) (A := A₀) (K := K₀) (CR := CR) (hpR := hpR)
      (ER := ER) (hxER := hxER) (Ξ := Ξ) (he := heSpin) (e := e.toMulEquiv)
      (qR := qR) (hqR := hqR) (hqRval := hqRval) (c := (center heven).val)
      (hc := hcprod heven) (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) («γ» := γ) (T₀ := T₀)
      (-γ) hneq k ν.ρ a
end EvenTable
/-- The five assertions of Lemma 12.10: inducing extensions, exhaustion, converse, and the odd and even Weyl multiplicity tables. The representations and quantifiers are those of the original matrix-coordinate assertion. Deliberately unmarked: a common assertion used in the three existing statements. -/
abbrev OriginalTypeBLemma1210Table (uNorm : Ñ ⧸ D̃ ≃* SignedPermutation J) : Prop :=
    letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
    (OriginalTypeBInducingExtensions (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (m := m) (ER := ER) ) ∧ (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ) (τ : FDRep ℂ K̃) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (hgτ : (preimageCover C K₀).IsGenuine τ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ (compactRootVectors hR) 2)
    (f : IntertwiningMap (τ.ρ.comp (coveredCartanInclusion hR)) δ.ρ) (hf : f ≠ 0),
    OriginalTypeBPetiteFactors (C := C) (θ := θ) (B := B) (CL := CL) (hpL := hpL)
      (CR := CR) (hpR := hpR) (e := e) (m := m) (ER := ER) δ τ ) ∧ (
    OriginalTypeBPetiteConverse (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (m := m) (ER := ER) ) ∧ (
    ∀ ho : Odd (Fintype.card J),
      OriginalTypeBOddSpinTable (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (ER := ER) ho uNorm ) ∧ (
    ∀ heven : Even (n + 1), ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
        (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
        OriginalTypeBEvenSpinRows (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (ER := ER) (m := m) heven Ξ label uNorm )
local notation "emb" => (Function.Embedding.inr : J ↪ T)
/-- The original geometric comparisons and the five assertions of Lemma 12.10, with one common full signed Weyl identification. This is the expanded conclusion of the existing algebraic and actual-spin statements. Deliberately unmarked: common notation for their unchanged conclusions. -/
abbrev OriginalTypeBLemma1210Conclusion : Prop :=
      ∃ (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
        (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
        (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
        (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
        (e : L × R ≃ₜ* K̃) (α₀ : a.root)
        (d : Ñ ≃* Np) (u : Ñ ⧸ D̃ ≃* SignedPermutation J) (m : M̃ ≃* Pc)
        (w : SignedPermutation J ≃* (IsKilling.rootSystem a).weylGroup) (v : a.root → Ñ),
        (∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat)) ∧
        (∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) ∧
        (∀ X : a, (d₀ (X : 𝔤) : Mat) =
          Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x X))
            (orthogonalProductSplitDiagonal emb (x X))ᵀ 0) ∧
        (∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X)))) ∧
        IsCoveringMap (c : K₀ → _) ∧ Function.Surjective c ∧
        (∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k)) ∧
        (∀ g, g ∈ A₀ ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices emb) ∧
        (∀ t : J → ℝ, ∃ g : A₀, (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t) ∧
        (∀ k, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
        e (CL.z, 1) = rot α₀ Real.pi ∧ e (CL.z, CR.z) = (preimageCover C K₀).z ∧
        (∀ α : a.root,
          let form := (IsKilling.rootSystem a).posRootForm ℤ
          let Long := ∀ β, form.rootLength β ≤ form.rootLength α
          (Long → (rot α (2 * Real.pi) : E) = C.z) ∧ (¬ Long → (rot α (2 * Real.pi) : E) = 1)) ∧
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        ((wp).ker).comap d.toMonoidHom = D̃ ∧
        (∀ g : Ñ, u (QuotientGroup.mk g) = wp (d g)) ∧
        (∀ h : M̃, ((m h).val.1.val.2, (m h).val.2.val) = e.symm ⟨h.val, h.property.2⟩) ∧
        m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR ∧
        m (preimageCover C M₀).z = typeBSpinCartanDiagonal CL CR ∧
        (∃ q : M̃ →* CR.preimage Ds, Function.Surjective q ∧ (∀ h, (q h : R) = (m h).val.2.val) ∧
          (∀ h, q h = 1 ↔ h = 1 ∨ h = prescribedRootElements hR α₀) ∧
          q (preimageCover C M₀).z = (preimageCover CR Ds).z) ∧
        (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
        (∀ α, (u.trans w) (QuotientGroup.mk (v α)) =
          RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α) ∧
        (∀ α, ((v α) ^ 2).val = (prescribedRootElements hR α : E)) ∧
        Finite M̃ ∧ Finite D̃ ∧ Finite Ñ ∧
    OriginalTypeBLemma1210Table (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (hpL := hpL)
      (CR := CR) (hpR := hpR) (e := e) (m := m) (ER := ER) u
include hR hpL hpR hm hmz hms hzER hxER in
/-- Lemma 12.10 on the original groups in matrix coordinates: all genuine pseudospherical inducing types and their unique extensions, exhaustion of every genuine petite compact type with a nonzero original inducing map, the full converse, and every odd and even Table 6 Weyl multiplicity. All table rows use the same full signed Weyl comparison `uNorm`. -/
theorem typeBOriginal_lemma1210_of_matrix_coordinates
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F) (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) (x : a ≃ₗ[ℝ] (J → ℝ))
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
    OriginalTypeBLemma1210Table (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (hpL := hpL)
      (CR := CR) (hpR := hpR) (e := e) (m := m) (ER := ER) uNorm := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e) (m := m) (hm := hm)
      (hmz := hmz) (α₀ := α₀) (hms := hms) (ER := ER) (hzER := hzER) (hxER := hxER)
      hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  · intro δ hps hgδ τ hiτ hsτ hgτ hlevel f hf; letI : Representation.IsIrreducible τ.ρ := hiτ
    exact exists_typeBOriginalGenuinePetite_exhaustion_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e) (m := m) (hm := hm)
      (hmz := hmz) (α₀ := α₀) (hms := hms) (ER := ER) (hzER := hzER) (hxER := hxER)
      hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he δ hps hgδ τ hsτ hgτ hlevel f hf
  · exact exists_typeBOriginalGenuinePetite_converse_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e) (m := m) (hm := hm)
      (hmz := hmz) (α₀ := α₀) (hms := hms) (ER := ER) (hzER := hzER) (hxER := hxER)
      hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hA hdir
  · intro ho
    obtain ⟨u', ⟨d', hd', hu'⟩, H⟩ := exists_typeBOriginalOddSpinTableMultiplicities_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e) (m := m) (hm := hm)
      (hmz := hmz) (α₀ := α₀) (hms := hms) (ER := ER) (hzER := hzER) (hxER := hxER)
      hn ho hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hA hdir
    have heq := typeBOriginalSignedWeylEquiv_eq (C := C) (θ := θ) (B := B) (CL := CL) (CR := CR) (e := e)
      d' dNorm u' uNorm hd' hdNorm hu' huNorm
    simpa only [heq] using H
  · intro heven
    obtain ⟨Ξ, label, u', ⟨d', hd', hu'⟩, H⟩ := exists_typeBOriginalEvenSpinTableMultiplicities_of_matrix_coordinates
      (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e) (m := m) (hm := hm)
      (hmz := hmz) (α₀ := α₀) (hms := hms) (ER := ER) (hzER := hzER) (hxER := hxER)
      hn heven hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hA hdir
    have heq := typeBOriginalSignedWeylEquiv_eq (C := C) (θ := θ) (B := B) (CL := CL) (CR := CR) (e := e)
      d' dNorm u' uNorm hd' hdNorm hu' huNorm
    exact ⟨Ξ, label, by simpa only [heq] using H⟩
include hxER in
/-- Lemma 12.10 implies the equality of petite Weyl constituents for each original genuine pseudospherical inducing representation. -/
theorem typeBOriginal_petiteWeylConstituents_of_lemma1210 [Finite M̃] (hn : 1 ≤ n)
    (d : Ñ ≃* Np) (u : Ñ ⧸ D̃ ≃* SignedPermutation J)
    (hd : ∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker : (wp).ker.comap d.toMonoidHom = D̃) (hu : ∀ g : Ñ, u (QuotientGroup.mk g) = wp (d g))
    (H : OriginalTypeBLemma1210Table (C := C) (θ := θ) (hs := hs) (hi := hi)
      (B := B) (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (hpL := hpL)
      (CR := CR) (hpR := hpR) (e := e) (m := m) (ER := ER) u)
    (b : (IsKilling.rootSystem a).Base) (s : b.support ≃ J)
    (hc : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (s i) (s j))
    (q : SignedPermutation J ≃* (IsKilling.rootSystem a).weylGroup)
    (hq : ∀ i : b.support, q (typeBStandardSimpleReflection n (s i)) =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) i)
    (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ) :
    ∃ (κ : Representation ℂ K̃ δ) (hκ : IsSmoothFiniteRepresentation (I := IK) inferInstance κ)
      (hδ : κ.comp (coveredCartanInclusion hR) = δ.ρ),
      HasRepresentationLevelAtMost _ κ hκ (compactRootVectors hR) (1 / 2) ∧
      petiteWeylConstituents (C.preimage A₀) K̃ (compactRootVectors hR) δ.ρ hδ =
        petiteIrreducibleWeylTypes (C.preimage A₀) K̃ (IsKilling.rootSystem a) b (u.trans q) := by
  classical
  letI : Finite ↥((C.preimage A₀) ⊓ K̃) := ‹Finite M̃›; let eK := e.toMulEquiv
  letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
  letI : LinearOrder T := originalExhaustionPositiveCoordinateOrder (n := n)
  letI : IsIrreducible δ.ρ := hps.1; obtain ⟨Ξ, label, hExt⟩ := H.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    _, hoddR, hevenR, hCanonical⟩ := hExt δ hps hgδ
  letI : IsIrreducible δR := hiδR; letI : IsIrreducible μR := hiR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  let κ := typeBOriginalRightCompactPullback eK μR
  obtain ⟨hsκ, hδ, _, hiκ, hhalfκ, hUnique⟩ := hCanonical; letI : IsIrreducible κ := hiκ
  let qR := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  have hqR : Function.Surjective qR := (typeBSpinCartanRight_surjective CL CR).comp m.surjective
  have unique (ν : Representation ℂ R δ) (hν : HasTypeBRightCompactPlaneLevel CR hpR ν (1 / 2))
      (hr : (ν.comp (CR.preimage Ds).subtype).comp qR = δ.ρ) : ν = μR := by
    obtain ⟨hsν, hbν⟩ := hν; obtain ⟨hsμ, hbμ⟩ := hhalfR
    apply eq_typeBCompact_of_half_level_cartan CR hpR inferInstance ν μR hsν hsμ hbν hbμ
    apply MonoidHom.ext; intro z; obtain ⟨y, rfl⟩ := hqR z
    exact (DFunLike.congr_fun hr y).trans ((DFunLike.congr_fun hδR y).symm.trans
        (DFunLike.congr_fun hresR (qR y)).symm)
  obtain ⟨δR', _, _, hδR', μR', hresR', _, _, hhalfR', hDegrees, hRight, hProduct⟩ :=
    H.2.2.1 δ hps hgδ
  have hμR' : μR' = μR := unique μR' hhalfR' (by
    rw [hresR']; exact hδR')
  subst μR'
  refine ⟨κ, hsκ, hδ, hhalfκ, ?_⟩
  apply petiteWeylConstituents_eq_of_signed_multiplicities (n := n)
    (compactRootVectors hR) δ.ρ hδ u (IsKilling.rootSystem a) b
    (t := .B (n + 1)) (Or.inl rfl) s hc q hq
    (isEmpty_embeddedG2_of_typeB_cartan (IsKilling.rootSystem a) b s hc)
  · intro τ hsτ hiτ hPetite ωW hiωW hEmbedding; letI := hiτ; letI := hiωW
    letI : Nontrivial (Representation.asModule ωW.ρ) :=
      IsSimpleModule.nontrivial ℂ[Ñ ⧸ D̃] (Representation.asModule ωW.ρ)
    letI : Nontrivial ωW := (Representation.asModuleEquiv ωW.ρ).symm.toEquiv.nontrivial
    obtain ⟨j, hj⟩ := hEmbedding
    letI : Nontrivial (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ τ.ρ) := hj.nontrivial
    obtain ⟨f, hf⟩ := exists_ne (0 : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ τ.ρ)
    obtain ⟨jδ, hjδ⟩ := (nontrivial_compactMultiplicity_iff_contains (δ := δ.ρ) (μ := τ.ρ) (C.preimage A₀) K̃).mp inferInstance
    have hgτ := compact_isGenuine_of_cartan_embedding C A₀ K₀ τ.ρ δ.ρ hgδ jδ hjδ
    obtain ⟨δS, _, _, hδS, μS, hresS, _, _, hhalfS, _, ρ, σ, _, _, hsρ, hsσ,
      ⟨Eτ⟩, _, _, hFactors, hTrivial⟩ := H.2.1 δ hps hgδ τ hsτ hgτ hPetite f hf
    have hμS : μS = μR := unique μS hhalfS (by rw [hresS]; exact hδS); subst μS
    rcases hFactors with ⟨hρ, _, k, hk, aσ⟩ | ⟨_, ⟨k, hk, hLeft⟩, hSpin⟩
    · obtain ⟨E⟩ := hTrivial hρ
      let E' := compactRepresentationEquiv_of_product (e := eK) τ.ρ E
      let MT := (compactMultiplicityRepresentationCongr (A := C.preimage A₀) (K := K̃) (μ₀ := κ) hδ E').trans
        (typeBOriginalRightTwoRowMultiplicityEquiv C A₀ K₀ CL CR eK d hd hker
          u hu δ.ρ κ hδ μR (Representation.Equiv.refl _) k σ.ρ aσ)
      let row := TypeBSpinTableSixRow.singleFactor
        (⟨false, by simp⟩ : TypeASpinLabel n) (⟨k, by omega⟩ : Fin ((n + 1) / 2 + 1))
      apply typeB_table_constituent u ωW.ρ row; exact (embedding_iff_of_equiv MT).mp ⟨j, hj⟩
    · let E := compactRepresentationEquiv_of_product (e := eK) τ.ρ Eτ.symm
      rcases Nat.even_or_odd (n + 1) with he | ho
      · have he' : Even (Fintype.card J) := by simpa using he
        obtain ⟨γ, hγ, ⟨ER₀⟩⟩ := hevenR he'; obtain ⟨ε, hε, ⟨ER₁⟩⟩ := hSpin.2 he'
        let T₀ : κ.Equiv (typeBOriginalRightCompactPullback eK
            (typeBRightEvenCompactHalfSpin ER.toMulEquiv he' γ)) :=
          Representation.Equiv.mk ER₀.toLinearEquiv (fun g ↦ ER₀.isIntertwining' (e.symm g).2)
        rcases hLeft with ⟨hsmall, ⟨EL⟩⟩ | ⟨hmid, _, _, _⟩
        · have hk' : 2 * k ≤ Fintype.card J := by simp only [Fintype.card_sum,
            Fintype.card_unit, Fintype.card_fin] at hsmall ⊢; omega
          let Tτ := E.trans (typeBOriginalExternalTensorEquiv eK EL ER₁)
          let MT := compactMultiplicityRepresentationCongr (A := C.preimage A₀) (K := K̃) (μ₀ := κ) hδ Tτ
          rcases typeBSignParityAlternatives k hk ε γ hε hγ with hp | hp
          · let row := TypeBSpinTableSixRow.evenExterior he k
              ⟨hk, by simp only [Fintype.card_fin] at hk'; omega⟩ false
            let M := typeBOriginalEvenExterior_equalParityMultiplicity C A₀ K₀ CL CR
              eK d hd hker u hu ER.toMulEquiv hxER he' δ.ρ κ hδ γ T₀ ε hε k hk' hp
            exact typeB_table_constituent u ωW.ρ row
              ((embedding_iff_of_equiv (MT.trans M)).mp ⟨j, hj⟩)
          · let row := TypeBSpinTableSixRow.evenExteriorOther he k
              ⟨hk, by simp only [Fintype.card_fin] at hk'; omega⟩ false
            let M := typeBOriginalEvenExterior_oppositeParityMultiplicity C A₀ K₀ CL CR
              eK d hd hker u hu ER.toMulEquiv hxER he' δ.ρ κ hδ γ T₀
              ε hε k hk hk' hp
            rw [show Fintype.card J + 1 - k = n + 2 - k by simp [Nat.add_assoc]] at M
            apply typeB_table_constituent u ωW.ρ row
            simpa [row, TypeBSpinTableSixRow.weylRepresentation, Fintype.card_fin,
              Nat.add_assoc] using (embedding_iff_of_equiv (MT.trans M)).mp ⟨j, hj⟩
        · simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hmid
          obtain ⟨m, hm⟩ := he; omega
      · have ho' : Odd (Fintype.card J) := by simpa using ho
        obtain ⟨ER₀⟩ := hoddR ho'; obtain ⟨ER₁⟩ := hSpin.1 ho'
        let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho').toAlgHom.toMonoidHom.comp
          (typeBRightComplexCliffordHom ER.toMulEquiv)
        let T₀ : κ.Equiv (typeBOriginalRightCompactPullback eK spin) :=
          Representation.Equiv.mk ER₀.toLinearEquiv (fun g ↦ ER₀.isIntertwining' (e.symm g).2)
        rcases hLeft with ⟨hsmall, ⟨EL⟩⟩ | ⟨hmid, z, hz, ⟨EL⟩⟩
        · have hk' : 2 * k < Fintype.card J := by
            simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hsmall ⊢
            obtain ⟨m, hm⟩ := ho; omega
          let Tτ := E.trans (typeBOriginalExternalTensorEquiv eK EL ER₁)
          let M := typeBOriginalOddExteriorMultiplicityEquiv C A₀ K₀ CL CR eK
            d hd hker u hu ER.toMulEquiv hxER ho' δ.ρ κ hδ T₀ k hk hk'
          let row := TypeBSpinTableSixRow.oddExterior ho k
            ⟨hk, by simp only [Fintype.card_fin] at hk'; omega⟩
          rw [show Fintype.card J + 1 - k = n + 2 - k by simp [Nat.add_assoc]] at M
          apply typeB_table_constituent u ωW.ρ row
          simpa [row, TypeBSpinTableSixRow.weylRepresentation, Fintype.card_fin,
            Nat.add_assoc] using
            (embedding_iff_of_equiv ((compactMultiplicityRepresentationCongr (A := C.preimage A₀) (K := K̃) (μ₀ := κ) hδ Tτ).trans M)).mp
              ⟨j, hj⟩
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; let k := r + 1
          letI : AddCommGroup (⋀[ℂ]^k (T → ℂ)) := originalOddSubmoduleGroup _
          have hcard : Fintype.card J = 2 * (k - 1) + 1 := by
            simp only [Fintype.card_sum, Fintype.card_unit] at hmid; omega
          have hk₁ : k - 1 + 1 = k := by omega
          let Tτ := E.trans (typeBOriginalExternalTensorEquiv eK EL ER₁)
          have M := typeBOriginalOddMiddleMultiplicityEquiv C A₀ K₀ CL CR eK
            d hd hker u hu ER.toMulEquiv hxER ho' δ.ρ κ hδ T₀ (k - 1) hcard z
              (by simpa only [hk₁] using hz)
          have hkB : k ≤ n + 1 := by simp only [Fintype.card_fin] at hcard; omega
          letI := signedSubsetRepresentation_irreducible («ι» := J) k (by simpa using hkB)
          letI := (irreducible_comp_surjective_iff u.toMonoidHom u.surjective
            (signedSubsetRepresentation («ι» := J) k)).mpr inferInstance
          exact Or.inl ⟨k, hkB, irreducible_embedding_iff_equiv.mp
            ((embedding_iff_of_equiv ((compactMultiplicityRepresentationCongr
              (A := C.preimage A₀) (K := K̃) (μ₀ := κ) hδ Tτ).trans M)).mp ⟨j, hj⟩)⟩
  · intro d hd
    let qd (j : ℕ) := (signedSubsetRepresentation («ι» := J) j).comp u.toMonoidHom
    by_cases hd₀ : d = 0
    · subst d; let Z := signedSubsetZeroEquivTrivial (n := n)
      let Z' : Representation.Equiv ((signedSubsetRepresentation («ι» := J) 0).comp u.toMonoidHom)
          (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ) :=
        Representation.Equiv.mk Z.toLinearEquiv (fun g ↦ Z.isIntertwining' (u g))
      let M := typeBOriginalCanonicalMultiplicityEquiv (C.preimage A₀) K̃ δ.ρ κ hδ
      exact ⟨FDRep.of κ, hsκ, hiκ, hhalfκ.mono (by norm_num),
        (Z'.trans M.symm).toIntertwiningMap, (Z'.trans M.symm).injective⟩
    let k := min d (n + 2 - d)
    have hk₀ : 0 < k := by dsimp [k]; omega
    have hdK : d = k ∨ d = Fintype.card J + 1 - k := by
      simp only [Fintype.card_fin]; dsimp [k]; omega
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have he' : Even (Fintype.card J) := by simpa using he
      obtain ⟨Ξ', label', hEven⟩ := H.2.2.2.2 he
      obtain ⟨δS, hiδS, hgδS, _, μS, κS, hsS, hδS, hPull, _, _, _, _, _, _, hhalfS,
        _, _, _, _, _, hRows, _, _⟩ := hEven.2 δ hps hgδ
      have hκS : κS = κ := hUnique κS hsS hδS hhalfS; clear hPull; subst κS
      have hk : 2 * k ≤ Fintype.card J := by
        simp only [Fintype.card_fin]; obtain ⟨m, hm⟩ := he; dsimp [k]; omega
      obtain ⟨_, _, ⟨M₁⟩, ⟨M₂⟩, _, _⟩ := hRows k hk₀ hk; rcases hdK with hdK | hdK
      · let b₁ := typeBSpinLabelParityShift he (label' (Quotient.mk _ ⟨FDRep.of δS, hiδS, hgδS⟩)) k
        let σ := typeBRightEvenCompactHalfSpin ER.toMulEquiv he' (typeBSpinLabelSign b₁)
        have hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ :=
          ⟨fun ho' ↦ ((Nat.not_even_iff_odd.mpr ho') he').elim,
            fun _ ↦ ⟨_, typeBSpinLabelSign_sq b₁, ⟨Representation.Equiv.refl _⟩⟩⟩
        obtain ⟨hi, _, hsμ, hp, _⟩ := hProduct
          (FDRep.of ((compactExteriorPowerRepresentation («ι» := T) k).comp CL.proj))
          (FDRep.of σ) ⟨k, hk₀, Or.inl ⟨by simp only [Fintype.card_sum, Fintype.card_unit]; omega,
            ⟨Representation.Equiv.refl _⟩⟩⟩ hσ
        refine ⟨FDRep.of (typeBOriginalExteriorProductCompact CL eK σ k), hsμ, hi, hp, ?_⟩
        let Ψ := compactMultiplicityRepresentation (A := C.preimage A₀) (K := K̃) (μ₀ := κ)
          (μ := typeBOriginalExteriorProductCompact CL eK σ k) hδ
        exact (congrArg (fun j ↦ ∃ f : IntertwiningMap (qd j) Ψ, Function.Injective f) hdK).mpr ⟨M₁.symm.toIntertwiningMap, M₁.symm.injective⟩
      · let b₂ := typeBSpinLabelParityShift he
          (label' (Quotient.mk _ ⟨FDRep.of δS, hiδS, hgδS⟩)) (k + 1)
        let σ := typeBRightEvenCompactHalfSpin ER.toMulEquiv he' (typeBSpinLabelSign b₂)
        have hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ :=
          ⟨fun ho' ↦ ((Nat.not_even_iff_odd.mpr ho') he').elim,
            fun _ ↦ ⟨_, typeBSpinLabelSign_sq b₂, ⟨Representation.Equiv.refl _⟩⟩⟩
        obtain ⟨hi, _, hsμ, hp, _⟩ := hProduct
          (FDRep.of ((compactExteriorPowerRepresentation («ι» := T) k).comp CL.proj))
          (FDRep.of σ) ⟨k, hk₀, Or.inl ⟨by simp only [Fintype.card_sum, Fintype.card_unit]; omega,
            ⟨Representation.Equiv.refl _⟩⟩⟩ hσ
        refine ⟨FDRep.of (typeBOriginalExteriorProductCompact CL eK σ k), hsμ, hi, hp, ?_⟩
        let Ψ := compactMultiplicityRepresentation (A := C.preimage A₀) (K := K̃) (μ₀ := κ)
          (μ := typeBOriginalExteriorProductCompact CL eK σ k) hδ
        exact (congrArg (fun j ↦ ∃ f : IntertwiningMap (qd j) Ψ, Function.Injective f) hdK).mpr ⟨M₂.symm.toIntertwiningMap, M₂.symm.injective⟩
    · have ho' : Odd (Fintype.card J) := by simpa using ho
      let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho').toAlgHom.toMonoidHom.comp
        (typeBRightComplexCliffordHom ER.toMulEquiv)
      have hSpin : HasTypeBOriginalRightSpinRow ER.toMulEquiv spin :=
        ⟨fun _ ↦ ⟨Representation.Equiv.refl _⟩, fun he' ↦ ((Nat.not_even_iff_odd.mpr ho') he').elim⟩
      obtain ⟨μS, κS, hsS, hδS, hPull, _, _, _, hhalfS, _, _, _, hOrd, hMid, _⟩ :=
        H.2.2.2.1 ho' δ hps hgδ
      have hκS : κS = κ := hUnique κS hsS hδS hhalfS; clear hPull; subst κS
      obtain ⟨r, hr⟩ := ho; by_cases hk : 2 * k < Fintype.card J
      · obtain ⟨M⟩ := (hOrd k hk₀ hk).1
        obtain ⟨hi, _, hsμ, hp, _⟩ := hProduct
          (FDRep.of ((compactExteriorPowerRepresentation («ι» := T) k).comp CL.proj))
          (FDRep.of spin) ⟨k, hk₀, Or.inl ⟨by
            simp only [Fintype.card_sum, Fintype.card_unit]; omega,
            ⟨Representation.Equiv.refl _⟩⟩⟩ hSpin
        refine ⟨FDRep.of (typeBOriginalExteriorProductCompact CL eK spin k), hsμ, hi, hp, ?_⟩
        let qpair := Representation.prod (qd k) (qd (Fintype.card J + 1 - k))
        have hj : ∃ j : IntertwiningMap (qd d) qpair, Function.Injective j := by
          rcases hdK with hdK | hdK
          · exact (congrArg (fun j ↦ ∃ f : IntertwiningMap (qd j) qpair, Function.Injective f) hdK).mpr ⟨IntertwiningMap.inl ℂ _ _, fun _ _ h ↦ congrArg Prod.fst h⟩
          · exact (congrArg (fun j ↦ ∃ f : IntertwiningMap (qd j) qpair, Function.Injective f) hdK).mpr ⟨IntertwiningMap.inr ℂ _ _, fun _ _ h ↦ congrArg Prod.snd h⟩
        exact (embedding_iff_of_equiv M).mpr hj
      · have hcard : Fintype.card J = 2 * r + 1 := by simpa using hr
        have hmid : 2 * (r + 1) = Fintype.card (Unit ⊕ₗ J) := by
          simpa using (show 2 * (r + 1) = 1 + (n + 1) by omega)
        have hdk : d = r + 1 := by simp only [Fintype.card_fin] at hk; dsimp [k] at hk; omega
        letI : AddCommGroup (⋀[ℂ]^(r + 1) (T → ℂ)) := originalOddSubmoduleGroup _
        let z := Complex.I ^ (r + 1)
        have hz : z * z = (-1 : ℂ) ^ (r + 1) := by rw [← mul_pow, Complex.I_mul_I]
        let ρ := (compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (r + 1) hmid z).toRepresentation.comp
          CL.proj
        obtain ⟨hi, _, hsμ, hp, _⟩ := hProduct (FDRep.of ρ) (FDRep.of spin)
          ⟨r + 1, by omega, Or.inr ⟨hmid, z, hz, ⟨Representation.Equiv.refl _⟩⟩⟩ hSpin
        obtain ⟨M⟩ := (hMid r hcard z hz).1
        refine ⟨FDRep.of (typeBOriginalMiddleProductCompact CL eK spin (r + 1) hmid z), hsμ, hi, hp, ?_⟩
        let Ψ := compactMultiplicityRepresentation (A := C.preimage A₀) (K := K̃) (μ₀ := κ)
          (μ := typeBOriginalMiddleProductCompact CL eK spin (r + 1) hmid z) hδ
        exact (congrArg (fun j ↦ ∃ f : IntertwiningMap (qd j) Ψ, Function.Injective f) hdk).mpr ⟨M.symm.toIntertwiningMap, M.symm.injective⟩
  · intro k hk; obtain ⟨ν, hν, aν⟩ := hDegrees k (by omega)
    obtain ⟨hi, _, hsν, hp, _⟩ := hRight k (by omega) ν hν aν
    let M := typeBOriginalRightTwoRowMultiplicityEquiv C A₀ K₀ CL CR eK d hd hker
      u hu δ.ρ κ hδ μR (Representation.Equiv.refl _) k ν.ρ aν
    exact ⟨FDRep.of (typeBOriginalRightCompactPullback eK ν.ρ), hsν, hi, hp, M.symm.toIntertwiningMap, M.symm.injective⟩
end OriginalMatrixAssembly
end Langlands.RealCoveringGroups
