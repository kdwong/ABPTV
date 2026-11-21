import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalOddSpinNormalizerMultiplicities

noncomputable section

open Matrix CliffordAlgebra Module Representation RealCoveringGroup LieAlgebra
open LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

attribute [local instance] originalOddRealModule originalOddScalarTower
  originalOddSubmoduleGroup tensorAddCommGroup directSumTensorAddCommGroup

section OriginalOddTableApplication

open DoubleCoverDifference

variable {n : ℕ} {EG HG EK HK EA HA G E L R : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "VL" => Unit ⊕ Fin (Fintype.card J - 2)
local notation "VR" => Fin (Fintype.card J - 2)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

local instance originalOddApplicationTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalOddApplicationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalOddApplicationMatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  (N).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  [IsKilling ℝ (GroupLieAlgebra IG G)] [IsKilling ℝ (typeB (Fin (n + 1)) ℝ)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → _))

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → _))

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
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))


include hR hpL hpR hm hmz hms hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- All odd-dimensional Table 6 multiplicities and nonzero occurrences
on the literal original groups, with the original signed Weyl quotient.
The normalizer comparison and the canonical spin target are constructed.

-/
theorem exists_typeBOriginalOddSpinTableMultiplicities_of_matrix_coordinates
    (hn : 1 ≤ n) (ho : Odd (Fintype.card J)) (hp : IsCoveringMap (C.proj : E → G))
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
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal Function.Embedding.inr t) :
    let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom ER.toMulEquiv)
    ∃ u : Ñ ⧸ D̃ ≃* SignedPermutation J,
      (∃ d : Ñ ≃* (orthogonalProductSplitNormalizer
          (Function.Embedding.inr : J ↪ T)).comap (CL.proj.prodMap CR.proj),
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        ∀ g : Ñ, u (QuotientGroup.mk g) = typeBSpinProductWeylAction CL CR (d g)) ∧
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
            (compactMultiplicityRepresentation (μ := μ₀) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation
              (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin 0) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          (∀ (k : ℕ) (hk : 0 < k) (hk' : 2 * k < Fintype.card J),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation
                (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k) hres)
              (((signedSubsetRepresentation («ι» := J) k).prod
                (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp
                  u.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k), f ≠ 0) ∧
          (∀ (m : ℕ) (hmiddle : Fintype.card J = 2 * m + 1) (a : ℂ)
            (ha : a * a = (-1 : ℂ)^(m + 1)),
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
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation
                (μ := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
              ((typeATwoRowFDRep n k).ρ.comp
                (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
            ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0) := by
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
  intro δ hps hgδ
  letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    hweightR, hoddR, hevenR, hcanonicalR⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  let μ₀ := typeBOriginalRightCompactPullback e.toMulEquiv μR
  obtain ⟨hs₀, hres, hg₀, hi₀, hhalf₀, hunique₀⟩ := hcanonicalR
  obtain ⟨TR⟩ := hoddR ho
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

end OriginalOddTableApplication

end Langlands.RealCoveringGroups
