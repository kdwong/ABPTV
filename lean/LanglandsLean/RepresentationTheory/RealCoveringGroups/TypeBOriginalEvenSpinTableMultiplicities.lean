import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinNormalizerMultiplicities

noncomputable section

open Matrix CliffordAlgebra Module Representation RealCoveringGroup LieAlgebra
open LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25

attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

attribute [local instance] originalEvenRealModule originalEvenScalarTower
  originalEvenRealEndAlgebra originalEvenExteriorFinite originalEvenTensorGroup

open DoubleCoverDifference

section OriginalEvenTableApplication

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

local notation "HS[" h "," ε "]" =>
  ↥(((typeBRightEvenCliffordExteriorEquiv («J» := J) h)
    (normalizedCoordinateCliffordVolume
      (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ)))
      (Pi.basisFun ℂ J))).eigenspace ε)

local instance originalEvenApplicationTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalEvenApplicationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalEvenApplicationMatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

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
set_option maxHeartbeats 8000000 in
/-- Both inducing labels, both exterior parities and the full original
Weyl multiplicities of Table 6 in even right dimension. The maximal
right Hodge contribution, degree-zero boundary and all opposite-label
zero assertions are included. The canonical target and actual quotient
comparisons are constructed on the original groups.

-/
theorem exists_typeBOriginalEvenSpinTableMultiplicities_of_matrix_coordinates
    (hn : 1 ≤ n) (heven : Even (n + 1)) (hp : IsCoveringMap (C.proj : E → G))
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
    let heSpin : Even (Fintype.card J) := by simpa using heven
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n)
      (u : Ñ ⧸ D̃ ≃* SignedPermutation J),
      (∃ d : Ñ ≃* (orthogonalProductSplitNormalizer
          (Function.Embedding.inr : J ↪ T)).comap (CL.proj.prodMap CR.proj),
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        ∀ g : Ñ, u (QuotientGroup.mk g) = typeBSpinProductWeylAction CL CR (d g)) ∧
      (∀ b₀ : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
        (hiσ : IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
        label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b₀ ∧
        IsPseudosphericalMType hR
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
        (preimageCover C M₀).IsGenuine
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom))) ∧
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
          (hiδR : IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
          δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩)
          let γ := typeBSpinLabelSign b₀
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
              let S₁ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (typeBSpinLabelSign b₁)
              let S₂ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (typeBSpinLabelSign b₂)
              HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₁ 0 S₁ ∧
              HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₂ 0 S₂ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₁]))
                (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k) hres)
                ((signedSubsetRepresentation («ι» := J) k).comp u.toMonoidHom)) ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₂]))
                (μ := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k) hres)
                ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp
                  u.toMonoidHom)) ∧
              (∃ f : CompactMultiplicity
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₁]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k), f ≠ 0) ∧
              ∃ f : CompactMultiplicity
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[heSpin,typeBSpinLabelSign b₂]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k), f ≠ 0) ∧
            (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
              (hν : IsTypeBRightCompactPetite CR hpR ν.ρ)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ) k ν.ρ),
              HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ k ν.ρ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation
                (μ := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
                ((typeATwoRowFDRep n k).ρ.comp
                  (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
              ∃ f : CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0) ∧
            (∀ (k : ℕ) (ν : FDRep ℂ R)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin (-γ)) k ν.ρ),
              Subsingleton (CompactMultiplicity (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ))) := by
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
  intro δ hps hgδ
  letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    oldWeight, hoddR, hevenR, hcanonicalR⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR
  letI : IsIrreducible μR := hiR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  letI : Nontrivial μR.asModule := IsSimpleModule.nontrivial ℂ[R] _
  letI : Nontrivial δ := μR.asModuleEquiv.symm.toEquiv.nontrivial
  let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩)
  let γ := typeBSpinLabelSign b₀
  let S₀ := typeBRightEvenCompactHalfSpin (n := n) ER.toMulEquiv heSpin γ
  have hchar (H' : Even (n + 1)) (v : δ) :
      μR ((Finset.univ : Finset (Fin ((n + 1) / 2))).toList.map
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
  have hqR : Function.Surjective qR :=
    (typeBSpinCartanRight_surjective CL CR).comp m.surjective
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
      rw [typeBSpinLabelParityShift_sign, ← mul_assoc, ← mul_pow]
      norm_num
      rfl
    have hp₂ : (-1 : ℂ)^(k - 1) * typeBSpinLabelSign b₂ = γ := by
      rw [typeBSpinLabelParityShift_sign]
      have hdegree : k + 1 = (k - 1) + 2 := by omega
      rw [hdegree, pow_add]
      have hs : (-1 : ℂ)^(k - 1) * (-1 : ℂ)^(k - 1) = 1 := by
        rw [← mul_pow]; norm_num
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
  · intro k hk ν hν a
    have aR := typeBRightCompactTwoRow_change_base CR μR S₀ TR k ν.ρ a
    exact ⟨(typeBRightCompactTwoRow_highestWeights CR hpR ER hzER hxER hn Ξ
        μR hgR hhalfR b₀ hchar k hk ν.ρ hν aR).2,
      ⟨typeBOriginalRightTwoRowMultiplicityEquiv C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu
        δ.ρ μ₀ hres μR Tμ k ν.ρ aR⟩,
      typeBOriginalRightTwoRow_occurs C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu
        δ.ρ μ₀ hres μR Tμ k hk ν.ρ aR⟩
  · intro k ν a
    exact typeBOriginalEvenTwoRow_nonoccurrence
      (C := C) (A := A₀) (K := K₀) (CR := CR) (hpR := hpR)
      (ER := ER) (hxER := hxER) (Ξ := Ξ) (he := heSpin) (e := e.toMulEquiv)
      (qR := qR) (hqR := hqR) (hqRval := hqRval) (c := (center heven).val)
      (hc := hcprod heven) (δ := δ.ρ) (μ₀ := μ₀) (hδ := hres) («γ» := γ) (T₀ := T₀)
      (-γ) hneq k ν.ρ a

end OriginalEvenTableApplication

end Langlands.RealCoveringGroups
