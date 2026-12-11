import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalOddSpinNormalizerMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinVolumeComparisons
noncomputable section
open Matrix CliffordAlgebra Module Representation RealCoveringGroup LieAlgebra
open LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators MonoidAlgebra
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option maxErrors 25
attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley
attribute [local instance] originalEvenRealModule originalEvenScalarTower
  originalEvenRealEndAlgebra originalEvenExteriorFinite originalEvenTensorGroup
section ScalarNonoccurrence
variable {H V W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
/-- An intertwiner is zero when one group element acts by distinct scalars
in its source and target. -/
theorem typeBIntertwiner_eq_zero_of_scalar_values
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W) (c : H)
    (a b : ℂ) (hab : a ≠ b) (hρ : ρ c = a • 1) (hσ : σ c = b • 1)
    (f : IntertwiningMap ρ σ) : f = 0 := by
  ext v; have h := f.isIntertwining _ _ c v; rw [hρ, hσ] at h
  have hz : (a - b) • f v = 0 := by
    simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul, sub_smul, sub_eq_zero] using h
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)
end ScalarNonoccurrence
section OriginalScalarNonoccurrence
variable {E L R Γ F V W : Type*} [Group E] [Group L] [Group R] [Group Γ] [AddCommGroup F] [Module ℂ
  F] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (A K : Subgroup E) (e : L × R ≃* K)
  (q : ↥(A ⊓ K) →* Γ) (hq : Function.Surjective q) (j : Γ →* R) (hval : ∀ x : ↥(A ⊓ K), (e.symm
  (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K) x)).2 = j (q x)) (δ : Representation ℂ ↥(A ⊓ K) F)
  (μ₀ : Representation ℂ K F) (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ) (μR
  : Representation ℂ R W) (T₀ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e μR))
include hq hval hδ T₀ in
/-- Distinct right Cartan scalars imply zero literal original Cartan Hom.
The surjective map is the actual original right Cartan projection. -/
theorem typeBOriginalRightScalar_nonoccurrence
    (ν : Representation ℂ R V) (c : Γ) (a b : ℂ) (hab : a ≠ b)
    (hν : ν (j c) = a • 1) (hμ : μR (j c) = b • 1) :
    Subsingleton (CompactMultiplicity A K δ (typeBOriginalRightCompactPullback e ν)) := by
  obtain ⟨x, hx⟩ := hq c
  have hsource : ((typeBOriginalRightCompactPullback e ν).comp
      (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K))) x = a • 1 := by
    change ν (e.symm (Subgroup.inclusion inf_le_right x)).2 = _; rw [hval, hx]; exact hν
  have htarget : δ x = b • 1 := by
    rw [← hδ]; apply LinearMap.ext; intro v; apply T₀.injective
    have h := T₀.toIntertwiningMap.isIntertwining _ _
      (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K) x) v
    change T₀ (μ₀ (Subgroup.inclusion inf_le_right x) v) =
      μR (e.symm (Subgroup.inclusion inf_le_right x)).2 (T₀ v) at h
    rw [hval, hx, hμ] at h; change T₀ (μ₀ (Subgroup.inclusion inf_le_right x) v) = T₀ (b • v)
    rw [map_smul]; simpa only [LinearMap.smul_apply, Module.End.one_apply] using h
  have hzero (f : CompactMultiplicity A K δ (typeBOriginalRightCompactPullback e ν)) : f = 0 :=
    typeBIntertwiner_eq_zero_of_scalar_values _ _ x a b hab hsource htarget f
  exact ⟨fun f g ↦ (hzero f).trans (hzero g).symm⟩
end OriginalScalarNonoccurrence
section RightTwoRowScalar
variable {n : ℕ} {R F V : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [ConnectedSpace R] [T2Space R] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
local notation "J" => Fin (n + 1)
local notation "N" => typeBRightCompactNormalizer CR
local notation "D" => (typeBRightCompactNormalizerPermutation CR).ker
local notation "Γ" => CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "w" => typeBRightCompactWeylEquiv CR
/-- The designated inducing scalar on the actual right Cartan is unchanged
through the two-row tensor construction. -/
theorem typeBRightCompactTwoRow_cartan_scalar
    (μR : Representation ℂ R F) (k : ℕ) (ν : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν)
    (c : Γ) (η : ℂ) (hc : μR c.val = η • 1) : ν c.val = η • 1 := by
  let cD := (typeBRightCompactNormalizerCartanEquiv CR).symm c
  have hcD : cD.val.val = c.val := by
    have h := congrArg Subtype.val ((typeBRightCompactNormalizerCartanEquiv CR).apply_symm_apply c)
    simpa only [typeBRightCompactNormalizerCartanEquiv_val] using h
  let σ := (typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom
  let τ := normalizerTensorRepresentation D (μR.comp (N).subtype) σ
  have hτ : τ cD.val = η • 1 := by
    apply TensorProduct.ext'; intro x v
    have hres := DFunLike.congr_fun
      (normalizerTensorRepresentation_restrict D (μR.comp (N).subtype) σ) cD
    change τ cD.val (x ⊗ₜ[ℂ] v) = η • (x ⊗ₜ[ℂ] v)
    change (normalizerTensorRepresentation D (μR.comp (N).subtype) σ).comp (D).subtype cD (x ⊗ₜ[ℂ] v) = _
    rw [hres]
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, Representation.trivial_apply]
    change x ⊗ₜ[ℂ] μR cD.val.val v = _; rw [hcD, hc]; simp
  obtain ⟨T⟩ := a; apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := T.surjective v
  have h := T.toIntertwiningMap.isIntertwining τ (ν.comp (N).subtype) cD.val x
  rw [hτ] at h; change T ((η • (1 : Module.End ℂ _)) x) = ν cD.val.val (T x) at h; rw [hcD] at h
  change ν c.val (T x) = η • T x
  simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using h.symm
end RightTwoRowScalar
section TwoRowBaseComparison
variable {n : ℕ} {R F W V : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [ConnectedSpace R] [T2Space R] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [AddCommGroup
  W] [Module ℂ W] [FiniteDimensional ℂ W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (CR
  : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
/-- A full compact equivalence of the extending factors transports the
specified actual two-row normalizer restriction. -/
theorem typeBRightCompactTwoRow_change_base (μ : Representation ℂ R F) (σ : Representation ℂ R W)
    (T : Representation.Equiv μ σ) (k : ℕ) (ν : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction CR σ k ν) :
    HasTypeBRightCompactTwoRowRestriction CR μ k ν := by
  let N := typeBRightCompactNormalizer CR; let D := (typeBRightCompactNormalizerPermutation CR).ker
  let w := typeBRightCompactWeylEquiv CR; let τ := (typeATwoRowFDRep n k).ρ.comp w.toMonoidHom
  let E : Representation.Equiv (normalizerTensorRepresentation D (μ.comp N.subtype) τ)
      (normalizerTensorRepresentation D (σ.comp N.subtype) τ) :=
    Representation.Equiv.mk
      (TensorProduct.congr (LinearEquiv.refl ℂ (typeATwoRowFDRep n k)) T.toLinearEquiv)
      fun g ↦ by
        apply TensorProduct.ext'; intro v x
        have h := T.toIntertwiningMap.isIntertwining _ _ g.val x
        change τ (QuotientGroup.mk g) v ⊗ₜ[ℂ] T (μ g.val x) =
          τ (QuotientGroup.mk g) v ⊗ₜ[ℂ] σ g.val (T x)
        exact congrArg (fun y ↦ τ (QuotientGroup.mk g) v ⊗ₜ[ℂ] y) h
  obtain ⟨a⟩ := a; exact ⟨E.trans a⟩
end TwoRowBaseComparison
section OriginalOppositeSigns
variable {n : ℕ} {G E L R F V : Type*} [Group G] [Group E] [Group L] [Group R] [TopologicalSpace R]
  [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "r" => ((n + 1) / 2)
variable [TopologicalSpace (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ)))))] [IsModuleTopology ℝ (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun
  _ : (Fin (n + 1)) ↦ (-1 : ℝ)))))] (C : AlgebraicDoubleCover G E) (A K : Subgroup G) (CL :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Unit ⊕ (Fin (n + 1)))) ℝ) L) (CR :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R) (hpR : IsCoveringMap
  (CR.proj : R → _)) (ER : R ≃ₜ* spinGroup ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))) (hxER : ∀ z, (CR.proj z).val = LinearMap.toMatrixAlgEquiv' (spinVectorAction
  ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) (ER z) : Module.End ℝ
  (((Fin (n + 1))) → ℝ))) (Ξ : TypeBRightCompactRowCoordinates CR hpR) (he : Even (Fintype.card
  ((Fin (n + 1)))))
local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "Γ" => CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "half[" ε "]" => typeBRightEvenCompactHalfSpin ER.toMulEquiv he ε
variable (e : L × R ≃* ((C.preimage K))) (qR : ↥((C.preimage A) ⊓ (C.preimage K)) →* (CR.preimage
  (diagonalSignsToSpecialOrthogonal («ι» := (Fin (n + 1)))).range)) (hqR : Function.Surjective qR)
  (hqRval : ∀ z : ↥((C.preimage A) ⊓ (C.preimage K)), (e.symm (Subgroup.inclusion (inf_le_right :
  ((C.preimage A) ⊓ (C.preimage K)) ≤ ((C.preimage K))) z)).2 = (qR z : R)) (c : (CR.preimage
  (diagonalSignsToSpecialOrthogonal («ι» := (Fin (n + 1)))).range)) (hc : c.val = ((Finset.univ :
  Finset (Fin (((n + 1) / 2)))).toList.map (fun i ↦ typeACoveredCompactPlaneRotation CR hpR (Ξ.e i)
  Real.pi)).prod) (δ : Representation ℂ ↥((C.preimage A) ⊓ (C.preimage K)) F) (μ₀ : Representation ℂ
  ((C.preimage K)) F) (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : ((C.preimage A) ⊓
  (C.preimage K)) ≤ ((C.preimage K)))) = δ) (γ : ℂ) (T₀ : Representation.Equiv μ₀
  (typeBOriginalRightCompactPullback e (typeBRightEvenCompactHalfSpin ER.toMulEquiv he γ)))
include hxER hqR hqRval hc hδ T₀ in
/-- Opposite half-spin signs have zero original inducing multiplicity. -/
theorem typeBOriginalEvenHalfSpin_nonoccurrence (ε : ℂ) (hneq : ε ≠ γ) :
    Subsingleton (CompactMultiplicity At Kt δ (typeBOriginalRightCompactPullback e half[ε])) := by
  have ha : half[ε] c.val = ((-Complex.I)^r * ε) • 1 := by
    rw [hc]; exact typeBRightEvenCompactHalfSpin_halfTurns CR hpR ER hxER Ξ he ε
  have hb : half[γ] c.val = ((-Complex.I)^r * γ) • 1 := by
    rw [hc]; exact typeBRightEvenCompactHalfSpin_halfTurns CR hpR ER hxER Ξ he γ
  have hab : (-Complex.I)^r * ε ≠ (-Complex.I)^r * γ :=
    fun h ↦ hneq (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) h)
  exact typeBOriginalRightScalar_nonoccurrence At Kt e qR hqR (Γ).subtype hqRval
    δ μ₀ hδ half[γ] T₀ half[ε] c _ _ hab ha hb
include hxER hqR hqRval hc hδ T₀ in
/-- The degree-zero exterior realization also has zero multiplicity for the
opposite inducing sign. -/
theorem typeBOriginalEvenDegreeZero_nonoccurrence (ε : ℂ) (hneq : ε ≠ γ) :
    Subsingleton (CompactMultiplicity
      (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] ↥(((typeBRightEvenCliffordExteriorEquiv («J» := J) he)
      (normalizedCoordinateCliffordVolume
        (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ)))
        (Pi.basisFun ℂ J))).eigenspace ε)))
      At Kt δ (typeBOriginalExteriorProductCompact CL e half[ε] 0)) := by
  letI := typeBOriginalEvenHalfSpin_nonoccurrence C A K CR hpR ER hxER Ξ he e qR hqR
    hqRval c hc δ μ₀ hδ γ T₀ ε hneq
  let E := compactMultiplicityRepresentationCongr
    (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] ↥(((typeBRightEvenCliffordExteriorEquiv («J» := J) he)
      (normalizedCoordinateCliffordVolume
        (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ)))
        (Pi.basisFun ℂ J))).eigenspace ε)))
    (U := ↥(((typeBRightEvenCliffordExteriorEquiv («J» := J) he) (normalizedCoordinateCliffordVolume
        (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ)))
        (Pi.basisFun ℂ J))).eigenspace ε))
    hδ (typeBOriginalDegreeZeroExteriorEquiv CL e half[ε])
  exact E.injective.subsingleton
include hxER hqR hqRval hc hδ T₀ in
/-- A two-row source over the other half-spin Cartan class has zero original
inducing multiplicity, in every degree. -/
theorem typeBOriginalEvenTwoRow_nonoccurrence
    (ε : ℂ) (hneq : ε ≠ γ) (k : ℕ) (ν : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction CR half[ε] k ν) :
    Subsingleton (CompactMultiplicity At Kt δ (typeBOriginalRightCompactPullback e ν)) := by
  have hε : half[ε] c.val = ((-Complex.I)^r * ε) • 1 := by
    rw [hc]; exact typeBRightEvenCompactHalfSpin_halfTurns CR hpR ER hxER Ξ he ε
  have hν := typeBRightCompactTwoRow_cartan_scalar CR half[ε] k ν a c _ hε
  have hγ : half[γ] c.val = ((-Complex.I)^r * γ) • 1 := by
    rw [hc]; exact typeBRightEvenCompactHalfSpin_halfTurns CR hpR ER hxER Ξ he γ
  have hab : (-Complex.I)^r * ε ≠ (-Complex.I)^r * γ :=
    fun h ↦ hneq (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) h)
  exact typeBOriginalRightScalar_nonoccurrence At Kt e qR hqR (Γ).subtype hqRval
    δ μ₀ hδ half[γ] T₀ ν c _ _ hab hν hγ
variable [IsIrreducible δ]
/-- In degree zero the designated half-spin source has only the canonical
one-dimensional trivial original Weyl multiplicity. -/
def typeBOriginalEvenDegreeZeroMultiplicityEquiv : Representation.Equiv
    (compactMultiplicityRepresentation
      (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] ↥(((typeBRightEvenCliffordExteriorEquiv («J» := J) he)
      (normalizedCoordinateCliffordVolume
        (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ)))
        (Pi.basisFun ℂ J))).eigenspace γ)))
      (μ := typeBOriginalExteriorProductCompact CL e half[γ] 0) hδ)
    (Representation.trivial ℂ
      (↥(Kt ⊓ Subgroup.normalizer At) ⧸ (At).subgroupOf (Kt ⊓ Subgroup.normalizer At)) ℂ) :=
  (compactMultiplicityRepresentationCongr hδ
    ((typeBOriginalDegreeZeroExteriorEquiv CL e half[γ]).trans T₀.symm)).trans
      (typeBOriginalCanonicalMultiplicityEquiv At Kt δ μ₀ hδ)
end OriginalOppositeSigns
end Langlands.RealCoveringGroups
