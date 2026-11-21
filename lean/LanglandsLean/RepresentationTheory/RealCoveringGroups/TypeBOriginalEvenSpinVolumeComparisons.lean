import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinOddExteriorMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinTableSixStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinEvenExteriorMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinVolumeLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordVolumeRotation

/-!
# Even right dimension in the original Table 6

Unverified draft; see original-even-spin-table-multiplicities-proof.md.
The volume signs are compared with the actual highest-weight signs before
the original multiplicities and their parity conditions are assembled.
-/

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

local instance originalEvenRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance originalEvenScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
local instance originalEvenRealEndAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom
local instance originalEvenExteriorFinite (k : ℕ) :
    Module.Finite ℂ (ExteriorAlgebra ℂ (Fin k → ℂ)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin k)).ExteriorAlgebra

local instance originalEvenTensorGroup (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] : AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

/-- The sign of a highest-weight label: true denotes a negative last coordinate. -/
def typeBSpinLabelSign {n : ℕ} (b : TypeASpinLabel n) : ℂ := if b.val then -1 else 1

theorem typeBSpinLabelSign_sq {n : ℕ} (b : TypeASpinLabel n) :
    typeBSpinLabelSign b * typeBSpinLabelSign b = 1 := by
  cases h : b.val <;> norm_num [typeBSpinLabelSign, h]

theorem typeBSpinLabelSign_injective {n : ℕ} :
    Function.Injective (typeBSpinLabelSign (n := n)) := by
  intro b c h
  apply Subtype.ext
  cases hb : b.val <;> cases hc : c.val <;> simp_all [typeBSpinLabelSign] <;> norm_num at h

/-- Multiplication of the highest-weight sign by the parity of an exterior degree. -/
def typeBSpinLabelParityShift {n : ℕ} (he : Even (n + 1))
    (b : TypeASpinLabel n) (k : ℕ) : TypeASpinLabel n :=
  ⟨Bool.xor (decide (Odd k)) b.val, fun _ ↦ he⟩

theorem typeBSpinLabelParityShift_sign {n : ℕ} (he : Even (n + 1))
    (b : TypeASpinLabel n) (k : ℕ) :
    typeBSpinLabelSign (typeBSpinLabelParityShift he b k) =
      (-1 : ℂ)^k * typeBSpinLabelSign b := by
  rcases Nat.even_or_odd k with hk | hk
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
    cases hb : b.val <;> simp [typeBSpinLabelParityShift, typeBSpinLabelSign, hno,
      hk.neg_one_pow, hb]
  · cases hb : b.val <;> simp [typeBSpinLabelParityShift, typeBSpinLabelSign, hk,
      hk.neg_one_pow, hb]

private theorem originalEven_irreducible_of_restriction
    {H K W : Type*} [Group H] [Group K] [AddCommGroup W] [Module ℂ W]
    (μ : Representation ℂ K W) (j : H →* K)
    [IsIrreducible (μ.comp j)] : IsIrreducible μ := by
  letI : Nontrivial (Subrepresentation μ) := ⟨⟨⊥, ⊤, fun h ↦
    bot_ne_top (α := Subrepresentation (μ.comp j))
      (Subrepresentation.toSubmodule_injective
        (congrArg (fun U : Subrepresentation μ ↦ U.toSubmodule) h))⟩⟩
  constructor
  intro U
  let U' : Subrepresentation (μ.comp j) :=
    ⟨U.toSubmodule, fun m ↦ U.apply_mem_toSubmodule (j m)⟩
  rcases eq_bot_or_eq_top U' with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun T : Subrepresentation (μ.comp j) ↦ T.toSubmodule) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun T : Subrepresentation (μ.comp j) ↦ T.toSubmodule) h))

section HalfSpinDefinitions

variable {n : ℕ} {R : Type*} [Group R]

local notation "J" => Fin (n + 1)
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "S" => ExteriorAlgebra ℂ (Fin ((n + 1) / 2) → ℂ)

theorem originalEvenCoordinate_ortho (i j : J) (hij : i ≠ j) :
    (Qc).IsOrtho (b i) (b j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

theorem originalEvenCoordinate_norm (i : J) : Qc (b i) = -1 := by
  simp [QuadraticMap.weightedSumSquares, Pi.basisFun_apply, Pi.single_apply]

theorem originalEvenVolume_sq :
    normalizedCoordinateCliffordVolume Qc b * normalizedCoordinateCliffordVolume Qc b = 1 :=
  normalizedCoordinateCliffordVolume_sq Qc b originalEvenCoordinate_ortho originalEvenCoordinate_norm

/-- The explicit actual right half-spin action with the specified normalized
volume eigenvalue. -/
def typeBRightEvenCompactHalfSpin
    (ER : R ≃* spinGroup Qr) (he : Even (Fintype.card J)) (ε : ℂ) :
    Representation ℂ R
      (↥(((typeBRightEvenCliffordExteriorEquiv («J» := J) he)
        (normalizedCoordinateCliffordVolume Qc b)).eigenspace ε)) :=
  (evenCliffordVolumeAction Qc b originalEvenCoordinate_ortho
    (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
      (typeBRightComplexCliffordHom ER)

end HalfSpinDefinitions

section RightVolumeAndWeights

variable {n : ℕ} {R V : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "Sr" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Ir" => 𝓘(ℝ, ↥Sr)

variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → _))
  (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hzER : (ER CR.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hxER : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER g) : Module.End ℝ ((Fin (n + 1)) → ℝ)))

local notation "Γ" => CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "γ" => typeACoveredCompactPlaneRotation CR hpR

include hxER in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized volume is the precise complex scalar multiple of the
actual product of consecutive plane half turns. -/
theorem typeBRight_normalizedVolume_eq_halfTurns
    (Ξ : TypeBRightCompactRowCoordinates CR hpR) (he : Even (n + 1)) :
    typeBEvenNormalizedVolume originalEvenCoordinate_ortho (by simpa using he) =
      (Complex.I ^ cliffordMonomialSquareExponent (n + 1) * (-1 : ℂ)^r) •
        typeBRightComplexCliffordHom ER.toMulEquiv
          (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) := by
  let Ω := spinCliffordVolume («J» := J) (-1) (by simpa using he)
  let c := ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod
  have hreal : evenCliffordSpinInclusion (ER c) = (-1 : ℝ)^r • Ω := by
    apply Subtype.ext
    exact spinCliffordVolume_eq_consecutiveHalfRotations (-1) (Or.inr rfl)
      CR hpR ER hxER Ξ.e Ξ.he₀ Ξ.he₁ he
  have hc : typeBRightComplexCliffordHom ER.toMulEquiv c =
      (-1 : ℂ)^r • complexifyCoordinateEvenClifford w Ω := by
    change complexifyCoordinateEvenClifford w (evenCliffordSpinInclusion (ER c)) = _
    rw [hreal, map_smul, ← algebraMap_smul ℂ ((-1 : ℝ)^r), map_pow]
    simp only [map_neg, map_one]
  let a : {a : Finset J // Even a.card} := ⟨Finset.univ, by simpa using he⟩
  have hΩ : Ω = cliffordOrderedEvenBasis Qr (Pi.basisFun ℝ J)
      (typeDCliffordCoordinate_ortho (-1)) a := by
    apply Subtype.ext
    rw [cliffordOrderedEvenBasis_val]
    rfl
  have hcomplex := complexifyCoordinateEvenClifford_basis w
    (typeDCliffordCoordinate_ortho (-1)) originalEvenCoordinate_ortho a
  rw [← hΩ] at hcomplex
  change _ = _ • typeBRightComplexCliffordHom ER.toMulEquiv c
  rw [hc, smul_smul, hcomplex]
  unfold typeBEvenNormalizedVolume
  congr 1
  rw [mul_assoc, ← mul_pow]
  norm_num

include hxER in
set_option backward.isDefEq.respectTransparency false in
/-- A normalized-volume scalar gives the exact actual half-turn character,
with the same sign as the highest-weight convention. -/
theorem typeBRight_halfTurns_character_of_normalizedVolume
    (Ξ : TypeBRightCompactRowCoordinates CR hpR) (he : Even (n + 1))
    (T : CliffordAlgebra.even Qc →ₐ[ℂ] Module.End ℂ V) (η : ℂ)
    (hη : T (typeBEvenNormalizedVolume originalEvenCoordinate_ortho (by simpa using he)) =
      η • (1 : Module.End ℂ V)) :
    (T.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv))
      (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) =
        ((-Complex.I)^r * η) • (1 : Module.End ℂ V) := by
  have hr : n + 1 = 2 * r := by obtain ⟨m, hm⟩ := he; omega
  have hphase : (-Complex.I)^r *
      (Complex.I ^ cliffordMonomialSquareExponent (n + 1) * (-1 : ℂ)^r) = 1 := by
    rw [show cliffordMonomialSquareExponent (n + 1) =
      cliffordMonomialSquareExponent (2 * r) from
      congrArg cliffordMonomialSquareExponent hr]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using typeB_evenSpinVolume_phase r
  have h := congrArg T (typeBRight_normalizedVolume_eq_halfTurns CR hpR ER hxER Ξ he)
  rw [hη, map_smul] at h
  have h' := congrArg (fun x : Module.End ℂ V ↦ (-Complex.I)^r • x) h
  rw [smul_smul, smul_smul, hphase, one_smul] at h'
  exact h'.symm

include hxER in
set_option backward.isDefEq.respectTransparency false in
/-- Every finite-dimensional complex even Clifford action is smooth and has
level at most one half on every actual right coordinate plane. -/
theorem typeBRight_complexEvenAction_halfLevel
    (T : CliffordAlgebra.even Qc →ₐ[ℂ] Module.End ℂ V) :
    HasTypeBRightCompactPlaneLevel CR hpR
      (T.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv)) (1 / 2) := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  let F : CliffordAlgebra.even Qr →ₐ[ℝ] Module.End ℂ V :=
    (T.restrictScalars ℝ).comp (complexifyCoordinateEvenClifford w)
  have heq : T.toMonoidHom.comp (typeBRightComplexCliffordHom ER.toMulEquiv) =
      evenCliffordCompactRepresentation (-1) ER F := rfl
  rw [heq]
  let hs := isSmoothFiniteRepresentation_evenCliffordCompact (-1) CR hpR ER F
  exact ⟨hs, hasRepresentationLevelAtMost_evenCliffordCompact
    (-1) CR hpR ER F (Or.inr rfl) hxER hs⟩

include hpR hzER hxER in
/-- Both explicit half-spin actions are actual genuine irreducible right
compact types, with irreducible Cartan restriction and half-level bounds. -/
theorem typeBRightEvenCompactHalfSpin_properties
    (he : Even (Fintype.card J)) (ε : ℂ) (hε : ε * ε = 1) :
    let σ := typeBRightEvenCompactHalfSpin ER.toMulEquiv he ε
    IsIrreducible (σ.comp (Γ).subtype) ∧ CR.IsGenuine σ ∧ IsIrreducible σ ∧
      HasTypeBRightCompactPlaneLevel CR hpR σ (1 / 2) := by
  intro σ
  obtain ⟨hi, hg⟩ := typeBRightCartan_explicit_halfSpin CR ER.toMulEquiv hxER
    originalEvenCoordinate_ortho hzER he (typeBRightEvenCliffordExteriorEquiv («J» := J) he)
    originalEvenVolume_sq ε hε
  letI : IsIrreducible (σ.comp (Γ).subtype) := hi
  exact ⟨hi, fun v ↦ hg v, originalEven_irreducible_of_restriction σ (Γ).subtype,
    typeBRight_complexEvenAction_halfLevel CR hpR ER hxER _⟩

include hxER in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit half-spin volume eigenvalue is exactly its scalar sign on
the actual consecutive half turns. -/
theorem typeBRightEvenCompactHalfSpin_halfTurns
    (Ξ : TypeBRightCompactRowCoordinates CR hpR) (he : Even (Fintype.card J)) (ε : ℂ) :
    typeBRightEvenCompactHalfSpin ER.toMulEquiv he ε
      (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) =
        ((-Complex.I)^r * ε) • 1 := by
  apply typeBRight_halfTurns_character_of_normalizedVolume CR hpR ER hxER Ξ (by simpa using he)
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [evenCliffordVolumeAction_apply_val, typeBEvenNormalizedVolume_val]
  exact Module.End.mem_eigenspace_iff.mp v.property

include hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A half-level type with the actual half-turn sign η is equivalent to the
explicit half-spin action with volume eigenvalue η. -/
theorem typeBRight_halfLevel_equiv_labelled_halfSpin
    (Ξ : TypeBRightCompactRowCoordinates CR hpR) (he : Even (Fintype.card J))
    (μ : Representation ℂ R V) [IsIrreducible μ] (hg : CR.IsGenuine μ)
    (hhalf : HasTypeBRightCompactPlaneLevel CR hpR μ (1 / 2))
    (η : ℂ) (hη : μ (((Finset.univ : Finset (Fin r)).toList.map
      (fun i ↦ γ (Ξ.e i) Real.pi)).prod) = ((-Complex.I)^r * η) • 1) :
    Nonempty (Representation.Equiv μ (typeBRightEvenCompactHalfSpin ER.toMulEquiv he η)) := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hs, hb⟩ := hhalf
  obtain ⟨ε, hε, ⟨A⟩⟩ := typeBRightCompact_genuine_half_level_equiv_halfSpin
    CR hpR ER hzER hxER he μ hg hs hb
  letI : Nontrivial (Representation.asModule μ) := IsSimpleModule.nontrivial ℂ[R] _
  letI : Nontrivial V := (Representation.asModuleEquiv μ).symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hav : A v ≠ 0 := fun h ↦ hv (A.injective (h.trans (map_zero A).symm))
  have h := A.toIntertwiningMap.isIntertwining _ _
    (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) v
  change A (μ (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) v) =
    typeBRightEvenCompactHalfSpin ER.toMulEquiv he ε (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) (A v) at h
  rw [hη, typeBRightEvenCompactHalfSpin_halfTurns CR hpR ER hxER Ξ he ε] at h
  have heq : (-Complex.I)^r * η = (-Complex.I)^r * ε := by
    have hscalar : (((-Complex.I)^r * η) • A v) = (((-Complex.I)^r * ε) • A v) := by
      simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using h
    have hav' : (A v).val ≠ 0 := fun H ↦ hav (Subtype.ext H)
    have hval : (((-Complex.I)^r * η) • (A v).val) =
        (((-Complex.I)^r * ε) • (A v).val) := congrArg Subtype.val hscalar
    have hz : (((-Complex.I)^r * η) - ((-Complex.I)^r * ε)) • (A v).val = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hval
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hav')
  have hsign : η = ε := mul_left_cancel₀ (pow_ne_zero r (neg_ne_zero.mpr Complex.I_ne_zero)) heq
  subst ε
  exact ⟨A⟩

include hzER hxER in
set_option backward.isDefEq.respectTransparency false in
/-- The volume sign is the last-coordinate highest-weight sign, in the
actual paired coordinates used for the right compact classification. -/
theorem typeBRightEvenCompactHalfSpin_highestWeight
    (hn : 1 ≤ n) (Ξ : TypeBRightCompactRowCoordinates CR hpR)
    (he : Even (Fintype.card J)) (b₀ : TypeASpinLabel n) :
    HasTypeBRightCompactRowHighestWeight CR hpR Ξ b₀ 0
      (typeBRightEvenCompactHalfSpin ER.toMulEquiv he (typeBSpinLabelSign b₀)) := by
  let σ := typeBRightEvenCompactHalfSpin ER.toMulEquiv he (typeBSpinLabelSign b₀)
  obtain ⟨hiΓ, hg, hi, hhalf⟩ := typeBRightEvenCompactHalfSpin_properties
    CR hpR ER hzER hxER he _ (typeBSpinLabelSign_sq b₀)
  letI : IsIrreducible (σ.comp (Γ).subtype) := hiΓ
  letI : IsIrreducible σ := hi
  letI : Nontrivial (Representation.asModule σ) := IsSimpleModule.nontrivial ℂ[R] _
  letI : Nontrivial _ := (Representation.asModuleEquiv σ).symm.toEquiv.nontrivial
  obtain ⟨ν, hν, a⟩ := exists_typeBRightCompactTwoRow_petite
    CR hpR ER hzER hxER hn σ hg hhalf 0 (Nat.zero_le _)
  apply (typeBRightCompactTwoRow_highestWeights CR hpR ER hzER hxER hn Ξ σ hg hhalf
    b₀ ?_ 0 (Nat.zero_le _) ν hν a).1
  intro H v
  exact LinearMap.congr_fun
    (typeBRightEvenCompactHalfSpin_halfTurns CR hpR ER hxER Ξ he (typeBSpinLabelSign b₀)) v

end RightVolumeAndWeights


end Langlands.RealCoveringGroups
