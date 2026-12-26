import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteCoreConverse

/-! # The genuine petite converse and even spin multiplicities in type B -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option maxErrors 25

section
open Matrix CliffordAlgebra Module Representation RealCoveringGroup LieAlgebra
open LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators MonoidAlgebra
attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley
attribute [local instance] complexModuleReal complexModuleScalarTower complexEndRealAlgebra
  originalEvenExteriorFinite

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
end

section
open Matrix CliffordAlgebra Module Representation RealCoveringGroup LieAlgebra
open LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators MonoidAlgebra
set_option maxHeartbeats 6500000
attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley
attribute [local instance] complexModuleReal complexModuleScalarTower complexEndRealAlgebra
  originalEvenExteriorFinite

section OriginalEvenNormalizer
variable {n : ℕ} {G E L R F : Type*} [Group G] [Group E] [Group L] [Group R] [AddCommGroup F]
  [Module ℂ F]
local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nm" => orthogonalProductSplitNormalizer emb
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "Ω" => normalizedCoordinateCliffordVolume Qc b
variable (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ ((Fin (n + 1)))) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R)
local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
local notation "D" => (At).subgroupOf N
local notation "Np" => (Nm).comap (CL.proj.prodMap CR.proj)
variable (e : L × R ≃* ((C.preimage K))) (d : (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A)
  : Set E) : Subgroup E)) ≃* (((orthogonalProductSplitNormalizer ((Function.Embedding.inr : (Fin (n
  + 1)) ↪ (Unit ⊕ (Fin (n + 1))))))).comap (CL.proj.prodMap CR.proj))) (hd : ∀ z : ↥(((C.preimage K)
  ⊓ Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup E)), (d z).val = e.symm ⟨z.val,
  z.property.1⟩) (hker : ((typeBSpinProductWeylAction CL CR)).ker.comap d.toMonoidHom =
  (((C.preimage A)).subgroupOf (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) :
  Subgroup E)))) (u : (↥(((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup
  E)) ⧸ (((C.preimage A)).subgroupOf (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E)
  : Subgroup E)))) ≃* SignedPermutation ((Fin (n + 1)))) (hu : ∀ z : ↥(((C.preimage K) ⊓
  Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup E)), u (QuotientGroup.mk z) =
  (typeBSpinProductWeylAction CL CR) (d z)) (ER : R ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ
  ((fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))) (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
  (spinVectorAction (QuadraticMap.weightedSumSquares ℝ ((fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) (ER r)
  : Module.End ℝ (((Fin (n + 1))) → ℝ))) (he : Even (Fintype.card ((Fin (n + 1)))))
local notation "t" => (((CL.proj.prodMap CR.proj).subgroupComap Nm).comp d.toMonoidHom)
local notation "s" => ER.toMonoidHom.comp ((MonoidHom.snd L R).comp
  ((Np).subtype.comp d.toMonoidHom))
local notation "FR" => typeBRightEvenCliffordExteriorEquiv («J» := J) he
local notation "comm" => fun g ↦ normalizedCoordinateCliffordVolume_commute_even Qc b
  typeB_negativeComplex_ortho (complexCoordinateSpinUnit w (s g) : CliffordAlgebra Qc)
    (complexCoordinateSpinUnit_mem_even w (s g))
local notation "beta[" ε "]" => (algebraVolumeEigenspace FR
  ((realSpinComplexUnits w).comp s) Ω comm ε).toRepresentation
local notation "half[" ε "]" => typeBRightEvenCompactHalfSpin (n := n) ER he ε
local notation "HS[" ε "]" => ↥(((FR) Ω).eigenspace ε)
include hd in
/-- The original right half-spin target restricts to the exact full
normalizer action used in the even Clifford multiplicity calculation. -/
theorem typeBOriginalEvenHalfSpin_normalizer_restriction (ε : ℂ) :
    compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e half[ε]) =
      beta[ε] := by
  apply MonoidHom.ext; intro z; apply LinearMap.ext; intro v; apply Subtype.ext
  change FR (complexCoordinateSpinUnit w (ER (e.symm ⟨z.val, z.property.1⟩).2) :
    CliffordAlgebra Qc) v.val = _
  rw [← hd z]
  rfl
include hd in
private theorem originalEven_tensorNormalizer_restriction {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ R W) (k : ℕ) :
    compactNormalizerTypeRestriction (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] W)) At Kt
      (typeBOriginalExteriorProductCompact CL e σ k) =
      Representation.tprod (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup (T) ℝ)
            (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t)
        (compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e σ)) := by
  apply MonoidHom.ext; intro z; apply TensorProduct.ext'; intro v x
  change TensorProduct.map _ _ (v ⊗ₜ[ℂ] x) = TensorProduct.map _ _ (v ⊗ₜ[ℂ] x)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  exact congrArg (fun p : L × R ↦
    (compactExteriorPowerRepresentation («ι» := T) k) (CL.proj p.1) v ⊗ₜ[ℂ]
      σ (e.symm ⟨z.val, z.property.1⟩).2 x) (hd z).symm
include hd in
/-- The actual original exterior and half-spin source has the full
normalizer restriction prescribed by the even Clifford theorem. -/
theorem typeBOriginalEvenExterior_normalizer_restriction (k : ℕ) (ε : ℂ) :
    compactNormalizerTypeRestriction (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) At Kt (typeBOriginalExteriorProductCompact CL e half[ε] k) =
      Representation.tprod (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup T ℝ)
            (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t) beta[ε] := by
  rw [originalEven_tensorNormalizer_restriction C A K CL CR e d hd half[ε] k]
  rw [typeBOriginalEvenHalfSpin_normalizer_restriction C A K CL CR e d hd ER he ε]
variable (δ : Representation ℂ ↥((C.preimage A) ⊓ (C.preimage K)) F) (μ₀ : Representation ℂ
  ((C.preimage K)) F) (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : ((C.preimage A) ⊓
  (C.preimage K)) ≤ ((C.preimage K)))) = δ) (γ : ℂ) (T₀ : Representation.Equiv μ₀
  (typeBOriginalRightCompactPullback e (typeBRightEvenCompactHalfSpin (n := n) ER he γ)))
include hker hu hxER he in
set_option maxHeartbeats 1000000 in
private def originalEvenMultiplicityOfRestrictions {X : Type*} [AddCommGroup X] [Module ℂ X]
    (FockEquiv : CliffordAlgebra Qc ≃ₐ[ℂ] Module.End ℂ X) (ε : ℂ) (hε : ε * ε = 1) (k m : ℕ)
    (hk : 2 * k ≤ Fintype.card J) (hm : 2 * m ≤ Fintype.card J)
    (hkm : k = m ∨ k = m + 1) (hpar : (-1 : ℂ)^m * ε = γ)
    (compactSource : Representation ℂ Kt ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε)))
    (compactTarget : Representation ℂ Kt ↥((FockEquiv Ω).eigenspace γ))
    (Tν : Representation.Equiv μ₀ compactTarget) (hsource : compactNormalizerTypeRestriction
      (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) At Kt compactSource =
      Representation.tprod (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ)
            (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t)
        (algebraVolumeEigenspace FockEquiv ((realSpinComplexUnits w).comp s) Ω comm ε).toRepresentation)
    (htarget : compactNormalizerTypeRestriction (F := ↥((FockEquiv Ω).eigenspace γ)) At Kt compactTarget =
      (algebraVolumeEigenspace FockEquiv ((realSpinComplexUnits w).comp s) Ω comm γ).toRepresentation) :
    Representation.Equiv (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) (μ := compactSource) hδ)
      ((signedSubsetRepresentation («ι» := J)
        (if k = m then m else Fintype.card J - m)).comp u.toMonoidHom) := by
  let a := compactMultiplicityRepresentation_targetEquivNormalizer
    (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε)))
    (W := ↥((FockEquiv Ω).eigenspace γ)) At Kt δ μ₀ compactSource compactTarget hδ Tν
  refine a.trans ?_; rw [hsource, htarget]
  have c := typeBSpinEvenExteriorMultiplicityEquiv w s D t
    (typeBOriginalTable_matrixCartan_image C A K CL CR d hker)
    typeB_negativeComplex_ortho originalEvenCoordinate_norm he
    (typeBCoveredNormalizerRightSpin_vector_general CL CR d ER hxER)
    FockEquiv ε γ hε k m hk hm hkm hpar
  rw [← typeBOriginalTable_signedQuotient_eq C A K CL CR d hker u hu]; exact c
include hd hker hu hxER in
/-- The full original even-dimensional multiplicity. The permitted equality
degree includes the right middle-Hodge case. -/
def typeBOriginalEvenExteriorMultiplicityEquiv (ε : ℂ) (hε : ε * ε = 1) (k m : ℕ)
    (hk : 2 * k ≤ Fintype.card J) (hm : 2 * m ≤ Fintype.card J)
    (hkm : k = m ∨ k = m + 1) (hpar : (-1 : ℂ)^m * ε = γ) :
    Representation.Equiv (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
      ((signedSubsetRepresentation («ι» := J)
        (if k = m then m else Fintype.card J - m)).comp u.toMonoidHom) := by
  exact originalEvenMultiplicityOfRestrictions
    (C := C) (A := A) (K := K) (CL := CL) (CR := CR) (d := d)
    (hker := hker) (u := u) (hu := hu) (ER := ER) (hxER := hxER) (he := he)
    (δ := δ) (μ₀ := μ₀) (hδ := hδ) (γ := γ) FR ε hε k m hk hm hkm hpar
    (typeBOriginalExteriorProductCompact CL e half[ε] k)
    (typeBOriginalRightCompactPullback e half[γ]) T₀
    (typeBOriginalEvenExterior_normalizer_restriction C A K CL CR e d hd ER he k ε)
    (typeBOriginalEvenHalfSpin_normalizer_restriction C A K CL CR e d hd ER he γ)
include hd hker hu hxER in
/-- The equal-degree parity gives the signed k-subset representation. -/
def typeBOriginalEvenExterior_equalParityMultiplicity (ε : ℂ) (hε : ε * ε = 1) (k : ℕ)
    (hk : 2 * k ≤ Fintype.card J) (hpar : (-1 : ℂ)^k * ε = γ) :
    Representation.Equiv (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
      ((signedSubsetRepresentation («ι» := J) k).comp u.toMonoidHom) := by
  let degreeEquivalence (j : ℕ) := Representation.Equiv (compactMultiplicityRepresentation
      (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε]))
      (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
    ((signedSubsetRepresentation («ι» := J) j).comp u.toMonoidHom)
  have hindex : (if k = k then k else Fintype.card J - k) = k := if_pos rfl
  exact (congrArg degreeEquivalence hindex).mp (typeBOriginalEvenExteriorMultiplicityEquiv
    C A K CL CR e d hd hker u hu ER hxER he δ μ₀ hδ γ T₀
    ε hε k k hk hk (Or.inl rfl) hpar)
include hd hker hu hxER in
/-- The adjacent-degree parity gives the signed complementary-subset representation. -/
def typeBOriginalEvenExterior_oppositeParityMultiplicity
    (ε : ℂ) (hε : ε * ε = 1) (k : ℕ) (hk₀ : 0 < k)
    (hk : 2 * k ≤ Fintype.card J) (hpar : (-1 : ℂ)^(k - 1) * ε = γ) :
    Representation.Equiv (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
      ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp u.toMonoidHom) := by
  have hneq : k ≠ k - 1 := by omega
  have hdegree : Fintype.card J - (k - 1) = Fintype.card J + 1 - k := by omega
  let degreeEquivalence (j : ℕ) := Representation.Equiv (compactMultiplicityRepresentation
      (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε]))
      (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
    ((signedSubsetRepresentation («ι» := J) j).comp u.toMonoidHom)
  have hindex : (if k = k - 1 then k - 1 else Fintype.card J - (k - 1)) =
      Fintype.card J + 1 - k := by rw [if_neg hneq, hdegree]
  exact (congrArg degreeEquivalence hindex).mp (typeBOriginalEvenExteriorMultiplicityEquiv
    C A K CL CR e d hd hker u hu ER hxER he δ μ₀ hδ γ T₀
    ε hε k (k - 1) hk (by omega) (Or.inr (by omega)) hpar)
include hd hker hu hxER hδ T₀ in
/-- Both parity alternatives give nonzero original Cartan quotient maps. -/
theorem typeBOriginalEvenExterior_occurs (ε : ℂ) (hε : ε * ε = 1) (k : ℕ) (hk₀ : 0 < k)
    (hk : 2 * k ≤ Fintype.card J)
    (hpar : (-1 : ℂ)^k * ε = γ ∨ (-1 : ℂ)^(k - 1) * ε = γ) :
    ∃ f : CompactMultiplicity (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) At Kt δ (typeBOriginalExteriorProductCompact CL e half[ε] k),
      f ≠ 0 := by
  rcases hpar with hpar | hpar
  · letI := typeBOriginalSignedSubset_nontrivial («J» := J) k (by omega)
    exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
      (typeBOriginalEvenExterior_equalParityMultiplicity C A K CL CR e d hd hker u hu
        ER hxER he δ μ₀ hδ γ T₀ ε hε k hk hpar)
  · letI := typeBOriginalSignedSubset_nontrivial («J» := J) (Fintype.card J + 1 - k) (by omega)
    exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
      (typeBOriginalEvenExterior_oppositeParityMultiplicity C A K CL CR e d hd hker u hu
        ER hxER he δ μ₀ hδ γ T₀ ε hε k hk₀ hk hpar)
end OriginalEvenNormalizer
end
open Matrix Module Set Representation RealCoveringGroup LieAlgebra LieModule
open LieAlgebra.Orthogonal Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators
attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup originalOddSubmoduleGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley
attribute [local instance] complexModuleReal complexModuleScalarTower
  originalEvenExteriorFinite
open DoubleCoverDifference

section ExteriorSpinOccurrences
variable {n : ℕ} {G E L R F V W : Type*} [Group G] [Group E] [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [ConnectedSpace R] [T2Space R] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [AddCommGroup
  V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Nm" => orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ T)
variable [TopologicalSpace (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ)))))] [IsModuleTopology ℝ (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun
  _ : (Fin (n + 1)) ↦ (-1 : ℝ)))))] (C : AlgebraicDoubleCover G E) (A K : Subgroup G) (CL :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ ((Fin (n + 1)))) ℝ) L) (CR :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R) (hpR : IsCoveringMap
  (CR.proj : R → _))
local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
variable (e : L × R ≃* ((C.preimage K))) (d : ((((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage
  A) : Set E) : Subgroup E))) ≃* ((((orthogonalProductSplitNormalizer (Function.Embedding.inr : (Fin
  (n + 1)) ↪ (Unit ⊕ (Fin (n + 1)))))).comap (CL.proj.prodMap CR.proj)))) (hd : ∀ g : ((((C.preimage
  K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup E))), (d g).val = e.symm ⟨g.val,
  g.property.1⟩) (hker : (((typeBSpinProductWeylAction CL CR))).ker.comap d.toMonoidHom =
  ((((C.preimage A)).subgroupOf (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) :
  Subgroup E))))) (u : ((((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup
  E))) ⧸ ((((C.preimage A)).subgroupOf (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set
  E) : Subgroup E)))) ≃* SignedPermutation ((Fin (n + 1)))) (hu : ∀ g : ((((C.preimage K) ⊓
  Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup E))), u (QuotientGroup.mk g) =
  ((typeBSpinProductWeylAction CL CR)) (d g)) (ER : R ≃ₜ* spinGroup
  ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))) (hzER : (ER CR.z :
  CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))) = -1)
  (hxER : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv' (spinVectorAction
  ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) (ER g) : Module.End ℝ
  (((Fin (n + 1))) → ℝ))) (δ : Representation ℂ ↥((C.preimage A) ⊓ (C.preimage K)) F) (μR :
  Representation ℂ R F) [IsIrreducible μR] (hgR : CR.IsGenuine μR) (hhalfR :
  HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2)) (μ₀ : Representation ℂ ((C.preimage K)) F) (hμ₀
  : μ₀ = typeBOriginalRightCompactPullback e μR) (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right :
  ((C.preimage A)) ⊓ ((C.preimage K)) ≤ ((C.preimage K)))) = δ)
include hd hker hu hzER hxER hgR hhalfR hμ₀ hδ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- Every native positive exterior or Hodge row with an actual right spin
row contains every original inducing type with the given canonical extension.
Both even inducing signs and the left middle boundary are included. -/
theorem typeBOriginalExteriorSpin_occurs (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ)
    (hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) :
    ∃ f : CompactMultiplicity (V := V ⊗[ℂ] W) At Kt δ ((Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom),
      f ≠ 0 := by
  letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hsR, hbR⟩ := hhalfR
  have target {X : Type} [AddCommGroup X] [Module ℂ X]
      (spinRep : Representation ℂ R X) (spinEquiv : Representation.Equiv μR spinRep) :
      Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e spinRep) :=
    Representation.Equiv.mk spinEquiv.toLinearEquiv fun k ↦ by
      rw [hμ₀]; exact spinEquiv.toIntertwiningMap.isIntertwining' (e.symm k).2
  obtain ⟨k, hk, hleft⟩ := hρ; rcases Nat.even_or_odd (n + 1) with he | ho
  · have he' : Even (Fintype.card J) := by simpa using he
    obtain ⟨ε, hε, ⟨B⟩⟩ := hσ.2 he'
    obtain ⟨γ, hγ, ⟨TR⟩⟩ := typeBRightCompact_genuine_half_level_equiv_halfSpin
      CR hpR ER hzER hxER he' μR hgR hsR hbR
    let T₀ := target _ TR; rcases hleft with ⟨hsmall, ⟨Aρ⟩⟩ | ⟨hmiddle, a, ha, ⟨Aρ⟩⟩
    · have hk' : 2 * k ≤ Fintype.card J := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsmall ⊢; omega
      have hp := typeBSignParityAlternatives k hk ε γ hε hγ
      have hf := typeBOriginalEvenExterior_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER he' δ μ₀ hδ γ T₀ ε hε k hk hk' hp
      exact typeBOriginalOccurrence_of_compact_equiv
        (typeBOriginalExternalTensorEquiv e Aρ B) (Subgroup.inclusion inf_le_right) δ hf
    · obtain ⟨r, hr⟩ := he
      simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle; omega
  · have ho' : Odd (Fintype.card J) := by simpa using ho
    obtain ⟨B⟩ := hσ.1 ho'
    obtain ⟨TR⟩ := typeBRightCompact_genuine_half_level_equiv_spin
      CR hpR ER hzER hxER ho' μR hgR hsR hbR
    let T₀ := target _ TR; rcases hleft with ⟨hsmall, ⟨Aρ⟩⟩ | ⟨hmiddle, a, ha, ⟨Aρ⟩⟩
    · have hk' : 2 * k < Fintype.card J := by
        obtain ⟨r, hr⟩ := ho
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsmall ⊢; omega
      have hf := typeBOriginalOddExterior_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER ho' δ μ₀ hδ T₀ k hk hk'
      exact typeBOriginalOccurrence_of_compact_equiv
        (typeBOriginalExternalTensorEquiv e Aρ B) (Subgroup.inclusion inf_le_right) δ hf
    · let m := k - 1
      have hdegree : m + 1 = k := by dsimp [m]; omega
      have hn : Fintype.card J = 2 * m + 1 := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle ⊢; omega
      simp only [Fintype.card_fin] at hn
      have ha' : a * a = (-1 : ℂ)^(m + 1) := by simpa only [hdegree] using ha
      have hf := typeBOriginalOddMiddle_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER ho' δ μ₀ hδ T₀ m (by simpa using hn) a ha'
      have hleftDegree : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
        have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
        rw [hcard]; simp only [Fintype.card_fin]; omega
      let degreeEquivalence (i : {l : ℕ // 2 * l = Fintype.card (Unit ⊕ₗ J)}) :=
        Representation.Equiv ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
            (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom)
          (typeBOriginalMiddleProductCompact CL e
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho').toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)) i.val i.property a)
      have E₀ : degreeEquivalence ⟨k, hmiddle⟩ := by
        refine Representation.Equiv.mk
          (TensorProduct.congr Aρ.toLinearEquiv B.toLinearEquiv) fun g ↦ ?_
        apply TensorProduct.ext'; intro v w
        have hA := Aρ.toIntertwiningMap.isIntertwining _ _ (e.symm g).1 v
        have hB := B.toIntertwiningMap.isIntertwining _ _ (e.symm g).2 w
        change Aρ (ρ (e.symm g).1 v) ⊗ₜ[ℂ] B (σ (e.symm g).2 w) = _
        exact congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) hA hB
      have hindices : (⟨m + 1, hleftDegree⟩ : {l : ℕ // 2 * l = Fintype.card (Unit ⊕ₗ J)}) =
          ⟨k, hmiddle⟩ := Subtype.ext hdegree
      have Eρσ : degreeEquivalence ⟨m + 1, hleftDegree⟩ :=
        (congrArg degreeEquivalence hindices.symm).mp E₀
      exact typeBOriginalOccurrence_of_compact_equiv (V := V ⊗[ℂ] W)
        (V' := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J)
          (m + 1) hleftDegree a).toSubmodule ⊗[ℂ]
          ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ))
        Eρσ (Subgroup.inclusion inf_le_right) δ hf
end ExteriorSpinOccurrences

end Langlands.RealCoveringGroups
