import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteConverse
/-! # Original inducing types, labelled compact extensions, and Definition 10.5

Unverified draft; see original-inducing-extension-labels-proof.md. The original Cartan, endpoint
and normalizer comparisons are retained. -/
noncomputable section
open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
section OriginalNormalizedData
open LieAlgebra LieAlgebra.Orthogonal LieModule DoubleCoverDifference
open Langlands.ClassicalAndExceptionalGroups
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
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
local notation "VL" => Unit ⊕ Fin (Fintype.card J - 2)
local notation "VR" => Fin (Fintype.card J - 2)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local instance originalInducingTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalInducingRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalInducingMatrixTopology : TopologicalSpace Mat :=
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
variable (hcases : TypeBOriginalProjectedRootCases CL CR e.toMulEquiv rot)
include hs hi hR in
/-- The original normalized root data and the original matrix realization
construct the projected-curve hypothesis used in the extension theorem. -/
theorem typeBOriginalInducing_projected_root_cases
    (hn : 1 ≤ n) (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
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
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) :
    ∀ α : a.root, (∃ (eL : (Fin 2 ⊕ VL) ≃ T) (eR : (Fin 2 ⊕ VR) ≃ J) (d : ℝ), (d = 1 ∨ d = -1) ∧
          ((∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
            orthogonalPairedPlaneRotation eL eR d t) ∨
           (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
            orthogonalPairedPlaneRotation eL eR d (-t)))) ∨
      (∃ eS : (Fin 2 ⊕ VL) ≃ T, (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
          orthogonalDoubledPlaneRotation (Q := J) eS t) ∨
        (∀ t, (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
          orthogonalDoubledPlaneRotation (Q := J) eS (-t))) := by
  classical
  let i : J := ⟨0, by omega⟩
  let j : J := ⟨1, by omega⟩
  have hij : i ≠ j := by intro H; have := congrArg Fin.val H; norm_num [i, j] at this
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv i j hij; let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) («J» := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  have hidS : Function.Surjective (LieGroups.homLieDifferential (I := IG) («J» := IG) idG) :=
    fun X ↦ ⟨X, hid X⟩
  have hD (X : 𝔤) : matrixGroupLieDifferential F hF X =
      (d₀ (LieGroups.homLieDifferential (I := IG) («J» := IG) idG X) : Mat) := by rw [hid, hd₀]
  have hp (α : a.root) (t : ℝ) : (CL.proj (e.symm (rot α t)).1, CR.proj (e.symm (rot α t)).2) =
        c ((preimageCover C K₀).proj (rot α t)) := by
    have H := he (e.symm (rot α t)); rw [e.apply_symm_apply] at H; exact H.symm
  intro α
  have H := ((hR.2.2.2.2.2 α).2.1).typeB_compactCurve_eq_standard a θ hs hi ha α
    (hR.2.2.2.2.2 α).1 d₀ hθd x hx u₀ hu₀ q₀ idG contMDiff_id
    Function.injective_id hidS F hF hD
    (fun t ↦ C.proj (rot α t : E)) (fun _ ↦ rfl)
    (fun t ↦ c ((preimageCover C K₀).proj (rot α t)))
    (fun t ↦ hblock ((preimageCover C K₀).proj (rot α t)))
  simpa only [hp] using H
include hR hpL hpR hcases in
theorem typeBOriginalInducing_endpoint_alternative (hn : 1 ≤ n) :
    ∀ α : a.root, e.symm (rot α Real.pi) = (CL.z, 1) ∨
      e.symm (rot α Real.pi) * e.symm (rot α Real.pi) = (CL.z, CR.z) := by
  exact typeBOriginalProduct_endpoint_cases_of_projected_curves hn CL hpL CR hpR
    (fun α t ↦ e.symm (rot α t))
    (fun α ↦ e.symm.continuous.comp (hR.2.2.2.2.2 α).2.1.1.continuous)
    (fun α ↦ by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one]) hcases
include hR hpL hpR hcases in
theorem typeBOriginalInducing_four_pi (hn : 1 ≤ n) : ∀ α : a.root, rot α (4 * Real.pi) = 1 := by
  intro α; let γ (t : ℝ) := e.symm (rot α t)
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := by
    dsimp only [γ]; rw [(hR.2.2.2.2.2 α).2.1.2.2.1, map_mul]
  have h2 : γ (2 * Real.pi) = γ Real.pi * γ Real.pi := by rw [← hadd, ← two_mul]
  have h4 : γ (4 * Real.pi) = γ (2 * Real.pi) * γ (2 * Real.pi) := by
    rw [← hadd, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring]
  apply e.symm.injective; change γ (4 * Real.pi) = e.symm 1; rw [map_one, h4, h2]
  rcases typeBOriginalInducing_endpoint_alternative C θ hs hi B a φ rot hR CL hpL CR hpR e hcases
      hn α with H | H
  · change γ Real.pi = (CL.z, 1) at H; rw [H]; simp [CL.z_mul_z]
  · change γ Real.pi * γ Real.pi = (CL.z, CR.z) at H; rw [H]; exact Prod.ext CL.z_mul_z CR.z_mul_z
variable (m : (C.preimage (compactCartanIntersection θ B)) ≃* (↥(fiberProduct (G :=
  ↥((diagonalSignsToSpecialOrthogonal («ι» := (Fin (n + 1)))).range)) (doubleCoverPullback (H :=
  ↥((diagonalSignsToSpecialOrthogonal («ι» := (Fin (n + 1)))).range)) CL
  ((specialOrthogonalFixExtraLine («J» := (Fin (n + 1)))).comp ((diagonalSignsToSpecialOrthogonal
  («ι» := (Fin (n + 1)))).range).subtype)) (preimageCover CR ((diagonalSignsToSpecialOrthogonal («ι»
  := (Fin (n + 1)))).range))))) (hm : ∀ y : C.preimage (compactCartanIntersection θ B), ((m
  y).val.1.val.2, (m y).val.2.val) = e.symm (coveredCartanInclusion hR y)) (hmz : m (preimageCover C
  (compactCartanIntersection θ B)).z = typeBSpinCartanDiagonal CL CR) (α₀ : a.root) (hms : m
  (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR)
include hR hpL hpR hcases hm hmz hms in
/-- All genuine original inducing types are precisely the pullbacks of
the actual genuine irreducible right Cartan types. -/
theorem typeBOriginalInducing_pseudospherical_iff_right
    (hn : 1 ≤ n) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (δ : Representation ℂ M̃ F) [Representation.IsIrreducible δ]
    (hg : (preimageCover C M₀).IsGenuine δ) :
    IsPseudosphericalMType hR δ ↔ ∃ σ : Representation ℂ (CR.preimage Ds) F,
        Representation.IsIrreducible σ ∧ (preimageCover CR Ds).IsGenuine σ ∧
        σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ := by
  have hend (α : a.root) : m (prescribedRootElements hR α) = typeBSpinCartanShort CL CR ∨
      m (prescribedRootElements hR α) * m (prescribedRootElements hR α) =
        typeBSpinCartanDiagonal CL CR := by
    have H := hm (prescribedRootElements hR α)
    change ((m (prescribedRootElements hR α)).val.1.val.2,
      (m (prescribedRootElements hR α)).val.2.val) = e.symm (rot α Real.pi) at H
    rcases typeBOriginalInducing_endpoint_alternative C θ hs hi B a φ rot hR CL hpL CR hpR e
        hcases hn α with hs | hl
    · left
      apply (typeBSpinProductCartanEquiv CL CR).symm.injective
      exact Subtype.ext (Subtype.ext (H.trans hs))
    · right
      apply (typeBSpinProductCartanEquiv CL CR).symm.injective
      exact Subtype.ext (Subtype.ext ((congrArg (fun p : L × R ↦ p * p) H).trans hl))
  have h := typeBOriginalCartan_pseudospherical_iff_right CL CR C M₀ m hmz
    (prescribedRootElements hR) ⟨α₀, hms⟩ hend δ hg
  exact ⟨fun H ↦ h.mp H.2, fun H ↦ ⟨inferInstance, h.mpr H⟩⟩
local instance originalInducingMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
local instance originalInducingCentralRadical : HasCentralRadical ℝ 𝔤 :=
  hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X
local notation "qComplex" => QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))
local notation "bComplex" => Pi.basisFun ℂ J

private theorem originalInducingNegativeComplex_ortho (i j : J) (hij : i ≠ j) :
    (qComplex).IsOrtho (bComplex i) (bComplex j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij
variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _
  : (Fin (n + 1)) ↦ (-1 : ℝ))))] (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ :
  (Fin (n + 1)) ↦ (-1 : ℝ)))) (hzER : (ER CR.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
  (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) = -1) (hxER : ∀ r, (CR.proj r).val =
  LinearMap.toMatrixAlgEquiv' (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n
  + 1)) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ ((Fin (n + 1)) → ℝ)))
/-- The labelled right extensions and their unique original half-level compact
pullbacks, for every genuine pseudospherical inducing representation.
Deliberately unmarked: the common conclusion of the two following existence results. -/
abbrev OriginalTypeBInducingExtensions : Prop :=
    letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hpR)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (σ : Representation ℂ (CR.preimage Ds) δ)
          (hiσ : IsIrreducible σ) (hgσ : (preimageCover CR Ds).IsGenuine σ)
          (μR : Representation ℂ R δ)
          (hsR : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μR),
          σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          μR.comp (CR.preimage Ds).subtype = σ ∧ CR.IsGenuine μR ∧ IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight CR hpR Ξ
            (label (Quotient.mk _ ⟨FDRep.of σ, hiσ, hgσ⟩)) 0 μR ∧
          (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv μR
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv μR
              ((evenCliffordVolumeAction (qComplex) (bComplex) originalInducingNegativeComplex_ortho
                (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
                (typeBRightComplexCliffordHom ER.toMulEquiv)))) ∧
          let μ := μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
          ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
            μ.comp (coveredCartanInclusion hR) = δ.ρ ∧
            (preimageCover C K₀).IsGenuine μ ∧ IsIrreducible μ ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
              (compactRootVectors hR) (1 / 2) ∧
            ∀ (ν : Representation ℂ K̃ δ)
              (hsν : IsSmoothFiniteRepresentation (I := IK) inferInstance ν),
              ν.comp (coveredCartanInclusion hR) = δ.ρ →
              HasRepresentationLevelAtMost (I := IK) inferInstance ν hsν
                (compactRootVectors hR) (1 / 2) → ν = μ
include hR hpL hpR hcases hm hmz hms hzER hxER in
/-- Every original genuine pseudospherical inducing type has its actual right Cartan type, its
labelled right spin extension, and its canonical original compact extension. The last sign is
fixed by the proved paired highest weight. The original extension is unique on its original
carrier. -/
theorem exists_typeBOriginalInducingExtensionLabels
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    OriginalTypeBInducingExtensions (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (m := m) (ER := ER) := by
  classical
  letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨Ξ, label, Hright⟩ := exists_typeBRightCompactSingleFactorRows CR hpR ER hzER hxER hn
  refine ⟨Ξ, label, ?_⟩
  intro δ hps hgδ; letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨σ, hiσ, hgσ, hσδ⟩ :=
    (typeBOriginalInducing_pseudospherical_iff_right C θ hs hi B a φ rot hR CL hpL CR hpR
      e hcases m hm hmz α₀ hms hn δ.ρ hgδ).mp hps
  letI : IsIrreducible σ := hiσ
  obtain ⟨μR, hresR, hgR, hiR, hhalfR, hweightR, _⟩ := Hright (FDRep.of σ) hiσ hgσ
  letI : IsIrreducible μR := hiR; obtain ⟨hsR, hlevelR⟩ := hhalfR
  let q := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  let qK := (MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom; let μ := μR.comp qK
  have hq (y : M̃) : (q y : R) = (e.symm (coveredCartanInclusion hR y)).2 :=
    congrArg Prod.snd (hm y)
  have hresμ : μ.comp (coveredCartanInclusion hR) = δ.ρ := by
    apply DFunLike.ext; intro y; have H := DFunLike.congr_fun hresR (q y)
    change μR (q y : R) = σ (q y) at H; rw [hq] at H; exact H.trans (DFunLike.congr_fun hσδ y)
  obtain ⟨hsμ, hlevelμ, _, hiμ⟩ := typeBOriginalCompact_halfLevel_of_right_extension
    CL hpL CR hpR e (coveredCartanInclusion hR) δ.ρ rot
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) hcases μR hresμ hsR hlevelR
  have hgμ : (preimageCover C K₀).IsGenuine μ := by
    intro v; have H := hm (preimageCover C M₀).z
    rw [hmz] at H; change (CL.z, CR.z) = e.symm (preimageCover C K₀).z at H
    change μR (e.symm (preimageCover C K₀).z).2 v = -v; rw [← H]; exact hgR v
  have hgen : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ rot p.1 p.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hproj ha]
    apply SetLike.coe_injective; exact PreconnectedSpace.connectedComponent_eq_univ _
  have hperiod := typeBOriginalInducing_four_pi C θ hs hi B a φ rot hR CL hpL CR hpR e hcases hn
  refine ⟨σ, hiσ, hgσ, μR, hsR, hσδ, hresR, hgR, hiR, ⟨hsR, hlevelR⟩, hweightR,
    (fun ho ↦ typeBRightCompact_genuine_half_level_equiv_spin CR hpR ER hzER hxER
      ho μR hgR hsR hlevelR),
    (fun he ↦ typeBRightCompact_genuine_half_level_equiv_halfSpin CR hpR ER hzER hxER
      he μR hgR hsR hlevelR), hsμ, hresμ, hgμ, hiμ, hlevelμ, ?_⟩
  intro ν hsν hνres hνlevel
  exact eq_of_pseudospherical_compact_restriction_eq hR hp hproj ha
    inferInstance hperiod ν μ hsν hsμ hνlevel hlevelμ (hνres.trans hresμ.symm)
include hR hpL hpR hcases hm hmz hms in
/-- Every actual genuine irreducible right Cartan representation gives
an original genuine pseudospherical inducing representation. -/
theorem typeBOriginalInducing_pullback_is_pseudospherical
    (hn : 1 ≤ n) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (σ : Representation ℂ (CR.preimage Ds) F) [IsIrreducible σ]
    (hgσ : (preimageCover CR Ds).IsGenuine σ) :
    let q := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
    IsPseudosphericalMType hR (σ.comp q) ∧ (preimageCover C M₀).IsGenuine (σ.comp q) := by
  intro q
  have hqs : Function.Surjective q := (typeBSpinCartanRight_surjective CL CR).comp m.surjective
  letI : IsIrreducible (σ.comp q) := (irreducible_comp_surjective_iff q hqs σ).mpr inferInstance
  have hqz : q (preimageCover C M₀).z = (preimageCover CR Ds).z := by
    change typeBSpinCartanRight CL CR (m (preimageCover C M₀).z) = _; rw [hmz]
    rfl
  have hg : (preimageCover C M₀).IsGenuine (σ.comp q) := by
    intro v; change σ (q (preimageCover C M₀).z) v = -v; rw [hqz]; exact hgσ v
  exact ⟨(typeBOriginalInducing_pseudospherical_iff_right C θ hs hi B a φ rot hR CL hpL CR hpR
    e hcases m hm hmz α₀ hms hn (σ.comp q) hg).mpr ⟨σ, inferInstance, hgσ, rfl⟩, hg⟩
include hR hpL hpR hcases hm hmz hms in
/-- Every spin label occurs among the original genuine pseudospherical
inducing types. Pullback through the actual Cartan projection reflects
equivalence by `typeBOriginalInducing_equiv_comp_surjective_iff`. -/
theorem typeBOriginalInducing_every_spin_label (hn : 1 ≤ n)
    (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n) :
    ∀ b : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
      (hiσ : IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
      label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b ∧
      IsPseudosphericalMType hR (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
      (preimageCover C M₀).IsGenuine
        (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) := by
  intro b; obtain ⟨x, hx⟩ := Quotient.exists_rep (label.symm b)
  letI : IsIrreducible x.obj.ρ := x.property.1
  have H := typeBOriginalInducing_pullback_is_pseudospherical
    C θ hs hi B a φ rot hR CL hpL CR hpR e hcases m hm hmz α₀ hms hn x.obj.ρ x.property.2
  exact ⟨x.obj, x.property.1, x.property.2,
    (congrArg label hx).trans (label.apply_symm_apply b), H.1, H.2⟩
include hR hpL hpR hm hmz hms hzER hxER in
/-- The original matrix and normalized-root coordinates construct all the projected curves required
by the inducing classification. The Cartan and compact maps are the actual maps constructed in
the preceding original Cartan-normalizer application; no projected-curve hypothesis is supplied. -/
theorem exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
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
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) :
    OriginalTypeBInducingExtensions (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (m := m) (ER := ER) := by
  have hcases' := typeBOriginalInducing_projected_root_cases
    («C» := C) («θ» := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (CR := CR) (e := e)
    hn ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  exact exists_typeBOriginalInducingExtensionLabels
    («C» := C) («θ» := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (hcases := hcases') (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER) hn hp hproj ha
section ExhaustionApplication
attribute [local instance] originalExhaustionRealModule originalExhaustionScalarTower
  originalExhaustionTensorGroup
/-- The original compact-factor decomposition and its exhaustive dichotomy: a trivial left factor
with a right two-row restriction, or a nontrivial left exterior factor with a right spin factor.
Deliberately unmarked: the conclusion of the following existence theorem. -/
abbrev OriginalTypeBPetiteFactors (δ : FDRep ℂ M̃) (τ : FDRep ℂ K̃) : Prop :=
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'; letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
    ∃ (δR : Representation ℂ (CR.preimage Ds) δ),
      IsIrreducible δR ∧ (preimageCover CR Ds).IsGenuine δR ∧
      δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
      ∃ (μ₀ : Representation ℂ R δ),
        μ₀.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel CR hpR μ₀ (1 / 2) ∧
        HasTypeBOriginalRightSpinRow ER.toMulEquiv μ₀ ∧
        ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), IsIrreducible ρ.ρ ∧ IsIrreducible σ.ρ ∧
          ∃ (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule
                (LieAlgebra.Orthogonal.so (Fin (n + 2)) ℝ)))) inferInstance ρ.ρ)
            (hσ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ),
            let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
              (σ.ρ.comp (MonoidHom.snd L R))
            Nonempty (Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom)) ∧
            ρ.ρ CL.z = 1 ∧ CR.IsGenuine σ.ρ ∧
            ((ρ.ρ = 1 ∧ Nonempty (Representation.Equiv ρ.ρ (Representation.trivial ℂ L ℂ)) ∧
              ∃ k : ℕ, k ≤ (n + 1) / 2 ∧ HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ.ρ) ∨
             (ρ.ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ ∧
               HasTypeBOriginalRightSpinRow ER.toMulEquiv σ.ρ)) ∧
            (ρ.ρ = 1 → Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
              (σ.ρ.comp (MonoidHom.snd L R))))
include hR hpL hpR hm hmz hms hzER hxER in
/-- Exhaustion on the literal original compact and Cartan subgroups. The actual Cartan projection
and the canonical inducing extension are constructed, and the nonzero original contravariant
occurrence is preserved. -/
theorem exists_typeBOriginalGenuinePetite_exhaustion_of_matrix_coordinates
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
    (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ) (τ : FDRep ℂ K̃) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (hgτ : (preimageCover C K₀).IsGenuine τ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ (compactRootVectors hR) 2)
    (f : IntertwiningMap (τ.ρ.comp (coveredCartanInclusion hR)) δ.ρ) (hf : f ≠ 0) :
    OriginalTypeBPetiteFactors (C := C) (θ := θ) (B := B) (CL := CL) (hpL := hpL)
      (CR := CR) (hpR := hpR) (e := e) (m := m) (ER := ER) δ τ := by
  let CL' := typeBPositiveCoordinateCover CL
  let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'; letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  letI : CompactSpace (L × R) :=
    Function.Surjective.compactSpace e.symm.continuous_toFun e.symm.surjective
  letI : CompactSpace L := Function.Surjective.compactSpace continuous_fst
    (fun l ↦ ⟨(l, (1 : R)), rfl⟩)
  letI : CompactSpace R := Function.Surjective.compactSpace continuous_snd
    (fun r ↦ ⟨((1 : L), r), rfl⟩)
  obtain ⟨Ξ, label, H⟩ := exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  obtain ⟨δR, hiδR, hgδR, μ₀, hs₀, hδR, hμres, hg₀, hi₀, hhalf₀,
    hweight₀, hodd₀, heven₀, hcanonical₀⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR; let qR := (typeBSpinCartanRight CL CR).comp m.toMonoidHom
  have hqR : Function.Surjective qR := (typeBSpinCartanRight_surjective CL CR).comp m.surjective
  have hqRval (y : M̃) : (e.symm (coveredCartanInclusion hR y)).2 = (qR y : R) :=
    (congrArg Prod.snd (hm y)).symm
  have hshort : coveredCartanInclusion hR (prescribedRootElements hR α₀) = e (CL.z, 1) := by
    apply e.symm.injective; rw [e.symm_apply_apply]; have H := hm (prescribedRootElements hR α₀)
    rw [hms] at H; exact H.symm
  have hcentral : e (CL.z, CR.z) = (preimageCover C K₀).z := by
    apply e.symm.injective; rw [e.symm_apply_apply]; have H := hm (preimageCover C M₀).z
    rw [hmz] at H; exact H
  have hscalar : τ.ρ (preimageCover C K₀).z = -1 := by apply LinearMap.ext; intro v; exact hgτ v
  have hblock' (k : L × R) : (F ((C.proj.comp (K̃).subtype) (e k)) : Mat) =
        orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2) := by
    change (F (((preimageCover C K₀).proj (e k)).val) : Mat) = _; rw [hblock, he]
  refine ⟨δR, hiδR, hgδR, hδR, μ₀, hμres, hg₀, hi₀, hhalf₀, ⟨hodd₀, heven₀⟩, ?_⟩
  obtain ⟨ρ, σ, hiρ, hiσ, hρ, hσ, ⟨Eprod⟩, hzρ, hgσ, eL, hleft, hdich⟩ :=
    exists_typeBOriginalCompact_petite_factors_of_normalized_roots
      hn CL hpL CR hpR ER hzER hxER e τ hτ (coveredCartanInclusion hR)
      (fun y z h ↦ Subtype.ext (congrArg (fun k : K̃ ↦ (k : E)) h))
      (prescribedRootElements hR α₀) hshort δ.ρ (hps.2 α₀) f hf
      (preimageCover C K₀).z hcentral hscalar a θ hs hi ha d₀ hθd x hx u₀ hu₀
      F hF hd₀ (C.proj.comp (K̃).subtype) hblock' φ rot
      (fun α ↦ (hR.2.2.2.2.2 α).1) (fun α ↦ (hR.2.2.2.2.2 α).2.1) hlevel
  letI : IsIrreducible ρ.ρ := hiρ; letI : IsIrreducible σ.ρ := hiσ
  let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R))
  let i := e.symm.toMulEquiv.toMonoidHom.comp (coveredCartanInclusion hR)
  let f' := cartanIntertwiner_pullback_compact_equiv e.toMulEquiv τ.ρ π Eprod
    (coveredCartanInclusion hR) δ.ρ f
  have hf' : f' ≠ 0 := cartanIntertwiner_pullback_compact_equiv_ne_zero
    e.toMulEquiv τ.ρ π Eprod (coveredCartanInclusion hR) δ.ρ f hf
  let g : IntertwiningMap (π.comp i) (δR.comp qR) :=
    ⟨f'.toLinearMap, fun h ↦ LinearMap.ext fun v ↦
      (f'.isIntertwining _ _ h v).trans
        (LinearMap.congr_fun (DFunLike.congr_fun hδR h) (f' v)).symm⟩
  have hg' : g ≠ 0 := by
    intro hz; apply hf'; apply IntertwiningMap.ext; apply LinearMap.ext; intro v
    exact congrArg (fun t : IntertwiningMap (π.comp i) (δR.comp qR) ↦ t v) hz
  have hrows := typeBOriginalCompactFactor_exhaustion hn CL hpL CR hpR ER hzER hxER
    i qR hqR hqRval δR hgδR μ₀ hμres hhalf₀ ρ.ρ σ.ρ hzρ hgσ hρ hσ eL hleft hdich g hg'
  refine ⟨ρ, σ, hiρ, hiσ, hρ, hσ, ⟨Eprod⟩, hzρ, hgσ, hrows, ?_⟩
  intro hzero; obtain ⟨a⟩ := typeBOriginalTrivialLeft_tensor_equiv ρ.ρ hzero σ.ρ
  exact ⟨Eprod.symm.trans a⟩
end ExhaustionApplication
section ConverseApplication
/-- Existence, petiteness, and original inducing occurrence for every permitted
two-row, exterior-spin, and middle-Hodge row, with all inducing types retained.
Deliberately unmarked: the full conclusion of the following converse theorem. -/
abbrev OriginalTypeBPetiteConverse : Prop :=
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
      (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
      ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
        (hiδR : IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
        δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
        ∃ μR : Representation ℂ R δ,
          μR.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μR ∧ IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2), ∃ ν : FDRep ℂ R, IsTypeBRightCompactPetite CR hpR ν.ρ ∧
            HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (hν : IsTypeBRightCompactPetite CR hpR ν.ρ)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            let μ := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ
            IsIrreducible μ ∧ (preimageCover C K₀).IsGenuine μ ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
                HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap (μ.comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0) ∧
          (∀ (ρ : FDRep ℂ L) (σ : FDRep ℂ R) (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ)
            (hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ.ρ),
            let μ := (Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
              (σ.ρ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
            IsIrreducible μ ∧ (preimageCover C K₀).IsGenuine μ ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
                HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap (μ.comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0)
include hR hpL hpR hm hmz hms hzER hxER in
/-- The full original converse: every permitted right two-row type, every native positive exterior
type, and both middle-Hodge types with a right spin row are genuine irreducible smooth petite
original compact types. Every stated original inducing occurrence is nonzero, and every allowed
two-row degree is realised. All original normalized roots are retained. -/
theorem exists_typeBOriginalGenuinePetite_converse_of_matrix_coordinates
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
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal Function.Embedding.inr t) :
    OriginalTypeBPetiteConverse (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
      (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e) (m := m) (ER := ER) := by
  letI : CompactSpace (L × R) :=
    Function.Surjective.compactSpace e.symm.continuous_toFun e.symm.surjective
  letI : CompactSpace L := Function.Surjective.compactSpace continuous_fst
    (fun l ↦ ⟨(l, (1 : R)), rfl⟩)
  letI : CompactSpace R := Function.Surjective.compactSpace continuous_snd
    (fun r ↦ ⟨((1 : L), r), rfl⟩)
  have hcases := typeBOriginalInducing_projected_root_cases
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (CR := CR) (e := e)
    hn ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  have hrot (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot α) := (hR.2.2.2.2.2 α).2.1.1
  have hrot0 (α : a.root) : rot α 0 = 1 := (hR.2.2.2.2.2 α).2.1.2.1
  have hrootVectors : compactRootVectors hR =
      (fun i : a.root ↦ rootCompactGenerator (rot i) (hrot0 i)) := rfl
  have hcentral : e (CL.z, CR.z) = (preimageCover C K₀).z := by
    apply e.symm.injective; rw [e.symm_apply_apply]; have H := hm (preimageCover C M₀).z
    rw [hmz] at H; exact H
  obtain ⟨d, u, m', hd, hker, hu, hm'⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerComparison_general CL CR C A₀ K₀ F hA hdir c
      e.toMulEquiv hblock he
  obtain ⟨Ξ, label, H⟩ := exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  intro δ hps hgδ; letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    hweightR, hoddR, hevenR, hcanonicalR⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR; letI : IsIrreducible μR := hiR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  let μ₀ := typeBOriginalRightCompactPullback e.toMulEquiv μR
  obtain ⟨hs₀, hres, hg₀, hi₀, hhalf₀, hunique₀⟩ := hcanonicalR
  let Tμ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv μR) :=
    Representation.Equiv.refl μ₀
  refine ⟨δR, hiδR, hgδR, hδR, μR, hresR, hgR, hiR, hhalfR, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨ν, hν, aν⟩ := exists_typeBRightCompactTwoRow_petite
      CR hpR ER hzER hxER hn μR hgR hhalfR k hk
    exact ⟨FDRep.of ν, hν, aν⟩
  · intro k hk ν hν aν μ
    obtain ⟨hiμ, hgμ, hsμ, hlevelμ⟩ := typeBOriginalRightPetite_converse_properties
      (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (rot := rot) (hrot := hrot) (hrot0 := hrot0) (hcases := hcases)
      (z := (preimageCover C K₀).z) (hz := hcentral) ν.ρ hν
    have hocc := typeBOriginalRightTwoRow_occurs C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu
      δ.ρ μ₀ hres μR Tμ k hk ν.ρ aν
    exact ⟨hiμ, fun v ↦ LinearMap.congr_fun hgμ v, hsμ, by rw [hrootVectors]; exact hlevelμ, hocc⟩
  · intro ρ σ hρ hσ μ
    obtain ⟨hiμ, hgμ, hsμ, hlevelμ⟩ := typeBOriginalExteriorSpin_converse_properties
      (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (rot := rot) (hrot := hrot) (hrot0 := hrot0) (hcases := hcases)
      (z := (preimageCover C K₀).z) (hz := hcentral)
      (ER := ER) (hzER := hzER) (hxER := hxER) ρ.ρ σ.ρ hρ hσ
    have hocc := typeBOriginalExteriorSpin_occurs
      (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e.toMulEquiv) (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
      (ER := ER) (hzER := hzER) (hxER := hxER) (δ := δ.ρ) (μR := μR) (hgR := hgR) (hhalfR := hhalfR)
      (μ₀ := μ₀) (hμ₀ := rfl) (hδ := hres) ρ.ρ σ.ρ hρ hσ
    exact ⟨hiμ, fun v ↦ LinearMap.congr_fun hgμ v, hsμ, by rw [hrootVectors]; exact hlevelμ, hocc⟩
end ConverseApplication
end OriginalNormalizedData
end Langlands.RealCoveringGroups
