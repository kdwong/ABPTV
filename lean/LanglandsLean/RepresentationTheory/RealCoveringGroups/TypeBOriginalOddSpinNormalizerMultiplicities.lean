import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGeneralCoveredNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinOddExteriorMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinTableSixStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap

/-!
# Odd right dimension in the original Table 6

Unverified draft; see original-odd-spin-table-multiplicities-proof.md.
All multiplicities are the contravariant multiplicities of Definition 10.5
on the literal original normalizer quotient.
-/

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

local instance originalOddRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance originalOddScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup

local instance (priority := 50) originalOddSubmoduleGroup
    {V : Type*} [AddCommMonoid V] [Module ℂ V] (U : Submodule ℂ V) :
    AddCommGroup U := Module.addCommMonoidToAddCommGroup ℂ

section CompactRows

variable {J : Type} {L R K V : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group L] [Group R] [Group K] [AddCommGroup V] [Module ℂ V]

local notation "T" => Unit ⊕ J

local instance originalOddPositiveOrder : LinearOrder T :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))

/-- Pullback of the actual right compact action to the original compact group. -/
def typeBOriginalRightCompactPullback (e : L × R ≃* K) (σ : Representation ℂ R V) :
    Representation ℂ K V :=
  σ.comp ((MonoidHom.snd L R).comp e.symm.toMonoidHom)

/-- The exterior-spin representation on the original compact group. -/
def typeBOriginalExteriorProductCompact
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (e : L × R ≃* K) (σ : Representation ℂ R V) (k : ℕ) :
    Representation ℂ K ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] V) :=
  (Representation.tprod
    ((compactExteriorPowerRepresentation («ι» := T) k).comp
      (CL.proj.comp (MonoidHom.fst L R)))
    (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom

/-- A left middle-Hodge representation tensored with the right compact action,
on the original compact group. The additional positive coordinate comes first. -/
def typeBOriginalMiddleProductCompact
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (e : L × R ≃* K) (σ : Representation ℂ R V)
    (k : ℕ) (hk : 2 * k = Fintype.card (Unit ⊕ₗ J)) (u : ℂ) :
    Representation ℂ K
      (↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) k hk u).toSubmodule ⊗[ℂ] V) :=
  (Representation.tprod
    (((compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) k hk u).toRepresentation).comp
      (CL.proj.comp (MonoidHom.fst L R)))
    (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom

/-- The degree-zero exterior-spin source is the actual right compact pullback. -/
def typeBOriginalDegreeZeroExteriorEquiv
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (e : L × R ≃* K) (σ : Representation ℂ R V) :
    Representation.Equiv (typeBOriginalExteriorProductCompact CL e σ 0)
      (typeBOriginalRightCompactPullback e σ) := by
  let F := (TensorProduct.congr (exteriorPower.zeroEquiv ℂ (T → ℂ))
    (LinearEquiv.refl ℂ V)).trans (TensorProduct.lid ℂ V)
  refine Representation.Equiv.mk F fun g ↦ ?_
  apply TensorProduct.ext'
  intro v w
  simp [typeBOriginalExteriorProductCompact, typeBOriginalRightCompactPullback,
    typeBOriginalExterior_degree_zero, F, Representation.tprod_apply,
    TensorProduct.map_tmul, TensorProduct.congr_tmul, map_smul]

end CompactRows

section DegreeZero

variable {G F : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] (A K : Subgroup G)

variable (δ : Representation ℂ ↥(A ⊓ K) F) [IsIrreducible δ]
  (μ₀ : Representation ℂ K F)

variable (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical extension has exactly a one-dimensional trivial original
Weyl multiplicity. This is the degree-zero boundary, without a second summand. -/
def typeBOriginalCanonicalMultiplicityEquiv : Representation.Equiv
    (compactMultiplicityRepresentation (μ := μ₀) hδ)
    (Representation.trivial ℂ
      (↥(K ⊓ Subgroup.normalizer (A : Set G)) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer (A : Set G))) ℂ) := by
  let S : ℂ ≃ₗ[ℂ] IntertwiningMap δ δ :=
    LinearEquiv.ofBijective (Algebra.linearMap ℂ (IntertwiningMap δ δ))
      (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := δ))
  let B : IntertwiningMap δ δ ≃ₗ[ℂ] CompactMultiplicity A K δ μ₀ :=
    { toFun := fun f ↦ ⟨f.toLinearMap, fun m ↦ by
        simpa only [hδ] using f.isIntertwining' m⟩
      invFun := fun f ↦ ⟨f.toLinearMap, fun m ↦ by
        simpa only [hδ] using f.isIntertwining' m⟩
      left_inv := fun f ↦ by ext v; rfl
      right_inv := fun f ↦ by ext v; rfl
      map_add' := fun f g ↦ by ext v; rfl
      map_smul' := fun z f ↦ by ext v; rfl }
  let T := (S).trans B
  have hT (z : ℂ) (v : F) : T z v = z • v := by
    simp [T, S, B, Algebra.algebraMap_eq_smul_one]
  let E : Representation.Equiv
      (Representation.trivial ℂ
        (↥(K ⊓ Subgroup.normalizer (A : Set G)) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer (A : Set G))) ℂ)
      (compactMultiplicityRepresentation (μ := μ₀) hδ) :=
    Representation.Equiv.mk T fun w ↦ by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
      apply LinearMap.ext
      intro z
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      change T z v = (compactMultiplicityRepresentation (μ := μ₀) hδ
        (QuotientGroup.mk n) (T z)) v
      rw [compactMultiplicityRepresentation_apply, hT, hT, map_smul]
      congr 1
      change v = μ₀ (Subgroup.inclusion inf_le_left n)
        (μ₀ (Subgroup.inclusion inf_le_left n⁻¹) v)
      simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
  exact E.symm

end DegreeZero

section NonzeroMultiplicity

variable {G F V X : Type*} [Group G]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] (A K : Subgroup G)
  {δ : Representation ℂ ↥(A ⊓ K) F} {μ₀ : Representation ℂ K F}
  {μ : Representation ℂ K V}

variable (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

/-- A nonzero target of a full original multiplicity equivalence gives an
actual nonzero original Cartan intertwiner. -/
theorem typeBOriginalMultiplicity_nonzero_of_equiv [Nontrivial X]
    (σ : Representation ℂ
      (↥(K ⊓ Subgroup.normalizer (A : Set G)) ⧸ A.subgroupOf (K ⊓ Subgroup.normalizer (A : Set G))) X)
    (e : Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ) σ) :
    ∃ f : CompactMultiplicity A K δ μ, f ≠ 0 := by
  letI : Nontrivial (CompactMultiplicity A K δ μ) :=
    e.toLinearEquiv.toEquiv.nontrivial
  exact exists_ne 0

end NonzeroMultiplicity

theorem typeBOriginalSignedSubset_nontrivial {J : Type} [Fintype J] [DecidableEq J]
    (k : ℕ) (hk : k ≤ Fintype.card J) :
    Nontrivial ((Set.powersetCard J k) → ℂ) := by
  let a : Fin k ↪ J := (Fin.castLEEmb hk).trans (Fintype.equivFin J).symm.toEmbedding
  letI : Nonempty (Set.powersetCard J k) := ⟨Set.powersetCard.ofFinEmb k J a⟩
  infer_instance

section OriginalNormalizer

variable {J : Type} {G E L R : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group G] [Group E] [Group L] [Group R]

local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nm" => orthogonalProductSplitNormalizer emb
local notation "wm" => orthogonalProductSplitWeylAction emb

variable (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)

local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
local notation "D" => (At).subgroupOf N
local notation "Np" => (Nm).comap (CL.proj.prodMap CR.proj)
local notation "wp" => typeBSpinProductWeylAction CL CR

variable (e : L × R ≃* C.preimage K)

variable (d : (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E) ≃*
  (orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ Unit ⊕ J)).comap
    (CL.proj.prodMap CR.proj))

variable (hd : ∀ n : ↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E), (d n).val = e.symm ⟨n.val, n.property.1⟩)

variable (hker : (typeBSpinProductWeylAction CL CR).ker.comap d.toMonoidHom =
  (C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E))

variable (u : (↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E) ⧸
  (C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)) ≃* SignedPermutation J)

variable (hu : ∀ n : ↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E),
  u (QuotientGroup.mk n) = typeBSpinProductWeylAction CL CR (d n))

local notation "t" => (((CL.proj.prodMap CR.proj).subgroupComap Nm).comp d.toMonoidHom)
local notation "M" => (wm).ker

include hker in
/-- The literal original Cartan denominator maps onto the full matrix Cartan. -/
theorem typeBOriginalTable_matrixCartan_image : (D).map t = M :=
  typeBCoveredNormalizerMatrixProjection_map_cartan_general CL CR d D hker

include hker hu in
/-- The quotient map in the exterior multiplicity calculation is the actual
original signed Weyl comparison, on every element of the quotient. -/
theorem typeBOriginalTable_signedQuotient_eq :
    (typeB_splitWeylEquiv («J» := J)).toMonoidHom.comp
      (QuotientGroup.map D M t ((Subgroup.map_le_iff_le_comap).mp
        (typeBOriginalTable_matrixCartan_image C A K CL CR d hker).le)) = u.toMonoidHom := by
  apply MonoidHom.ext
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  exact (hu n).symm

include hker in
/-- The compact product comparison maps the original denominator onto the
kernel of the full signed action on the covered compact product. -/
theorem typeBOriginalTable_coveredCartan_image : (D).map d.toMonoidHom = (wp).ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change d x ∈ (wp).ker
    exact (show x ∈ (wp).ker.comap d.toMonoidHom by rw [hker]; exact hx)
  · intro hy
    obtain ⟨x, rfl⟩ := d.surjective y
    refine Subgroup.mem_map.mpr ⟨x, ?_, rfl⟩
    rw [← hker]
    exact hy

local notation "wgt" => fun _ : J ↦ (-1 : ℝ)
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ wgt
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (wgt j : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "S" => ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ)

private theorem originalOddCoordinate_ortho (i j : J) (hij : i ≠ j) :
    (Qc).IsOrtho (b i) (b j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

private theorem originalOddCoordinate_norm (i : J) : Qc (b i) = -1 := by
  simp [QuadraticMap.weightedSumSquares, Pi.basisFun_apply, Pi.single_apply]

variable (ER : R ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
variable (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (J → ℝ)))
variable (ho : Odd (Fintype.card J))

local notation "FR" => typeBRightOddCliffordExteriorEquiv («J» := J) ho
local notation "spin" => (FR).toAlgHom.toMonoidHom.comp (typeBRightComplexCliffordHom ER)
local notation "s" => ER.toMonoidHom.comp ((MonoidHom.snd L R).comp
  (((Nm).comap (CL.proj.prodMap CR.proj)).subtype.comp d.toMonoidHom))
local notation "beta" => (FR).toAlgHom.toMonoidHom.comp
  ((Units.coeHom (CliffordAlgebra.even Qc)).comp ((realSpinComplexEvenUnits wgt).comp s))

include hd in
/-- The actual original spin pullback restricts to the full right spin action
used in the odd Clifford multiplicity theorem. -/
theorem typeBOriginalOddSpin_normalizer_restriction :
    compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e spin) = beta := by
  apply MonoidHom.ext
  intro n
  change spin (e.symm ⟨n.val, n.property.1⟩).2 = _
  rw [← hd n]
  rfl

include hd in
/-- The actual original exterior-spin source has the precise restriction
required by the odd-dimensional Clifford multiplicity theorem. -/
theorem typeBOriginalOddExterior_normalizer_restriction (k : ℕ) :
    compactNormalizerTypeRestriction (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] S)) At Kt (typeBOriginalExteriorProductCompact CL e spin k) =
      Representation.tprod
        (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t) beta := by
  apply MonoidHom.ext
  intro n
  apply TensorProduct.ext'
  intro v w
  change TensorProduct.map _ _ (v ⊗ₜ[ℂ] w) = TensorProduct.map _ _ (v ⊗ₜ[ℂ] w)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  exact congrArg (fun p : L × R ↦
    (compactExteriorPowerRepresentation («ι» := T) k) (CL.proj p.1) v ⊗ₜ[ℂ] spin p.2 w)
      (hd n).symm

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

variable (δ : Representation ℂ ↥(C.preimage A ⊓ C.preimage K) F)

variable (μ₀ : Representation ℂ (C.preimage K) F)

variable (hδ : μ₀.comp (Subgroup.inclusion
  (inf_le_right : C.preimage A ⊓ C.preimage K ≤ C.preimage K)) = δ)

variable (T₀ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e
  ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
    (typeBRightComplexCliffordHom ER))))

include hd hker hu hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- The full original contravariant Weyl multiplicity for every ordinary
positive left exterior degree in odd right dimension. -/
def typeBOriginalOddExteriorMultiplicityEquiv (k : ℕ)
    (hk : 0 < k) (hk' : 2 * k < Fintype.card J) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] S)) (μ := typeBOriginalExteriorProductCompact CL e spin k) hδ)
      (((signedSubsetRepresentation («ι» := J) k).prod
        (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp u.toMonoidHom) := by
  let a := compactMultiplicityRepresentation_targetEquivNormalizer
    (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] S)) (W := S) At Kt
    δ μ₀ (typeBOriginalExteriorProductCompact CL e spin k)
    (typeBOriginalRightCompactPullback e spin) hδ T₀
  have ht := typeBOriginalTable_matrixCartan_image C A K CL CR d hker
  let c := typeBSpinOddExteriorMultiplicityEquiv wgt s D t ht
    originalOddCoordinate_ortho originalOddCoordinate_norm ho
    (typeBCoveredNormalizerRightSpin_vector_general CL CR d ER hxER) FR k hk hk'
  have hq := typeBOriginalTable_signedQuotient_eq C A K CL CR d hker u hu
  have c' : Representation.Equiv
      (normalizerMultiplicityRepresentation D
        (compactNormalizerTypeRestriction (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] S)) At Kt (typeBOriginalExteriorProductCompact CL e spin k))
        (compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e spin)))
      (((signedSubsetRepresentation («ι» := J) k).prod
        (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp u.toMonoidHom) := by
    rw [typeBOriginalOddExterior_normalizer_restriction C A K CL CR e d hd ER ho k,
      typeBOriginalOddSpin_normalizer_restriction C A K CL CR e d hd ER ho]
    refine Representation.Equiv.mk c.toLinearEquiv fun w ↦ ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    change c.toLinearMap.comp _ =
      (((signedSubsetRepresentation («ι» := J) k).prod
        (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)))
          (u (QuotientGroup.mk n))).comp c.toLinearMap
    rw [hu n]
    exact c.toIntertwiningMap.isIntertwining' (QuotientGroup.mk n)
  exact a.trans c'

include hd in
/-- The original middle-Hodge-spin source has the exact restriction used in
the odd Clifford middle-degree multiplicity calculation. -/
theorem typeBOriginalOddMiddle_normalizer_restriction
    (m : ℕ) (hn : Fintype.card J = 2 * m + 1) (a : ℂ) :
    let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
      have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
      omega
    compactNormalizerTypeRestriction (F := (↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] S)) At Kt
      (typeBOriginalMiddleProductCompact CL e spin (m + 1) hk a) =
      Representation.tprod
        (((compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toRepresentation).comp
          (((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype).comp t)) beta := by
  intro hk
  apply MonoidHom.ext
  intro n
  apply TensorProduct.ext'
  intro v w
  change TensorProduct.map _ _ (v ⊗ₜ[ℂ] w) = TensorProduct.map _ _ (v ⊗ₜ[ℂ] w)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  exact congrArg (fun p : L × R ↦
    (compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toRepresentation
      (CL.proj p.1) v ⊗ₜ[ℂ] spin p.2 w) (hd n).symm

include hd hker hu hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- Both original left middle-Hodge constituents have the same single signed
subset multiplicity, with the full original Weyl action. -/
def typeBOriginalOddMiddleMultiplicityEquiv
    (m : ℕ) (hn : Fintype.card J = 2 * m + 1) (a : ℂ)
    (ha : a * a = (-1 : ℂ)^(m + 1)) :
    let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
      have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
      omega
    Representation.Equiv
      (compactMultiplicityRepresentation
        (V := (↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] S)) (μ := typeBOriginalMiddleProductCompact CL e spin (m + 1) hk a) hδ)
      ((signedSubsetRepresentation («ι» := J) (m + 1)).comp u.toMonoidHom) := by
  intro hk
  let a₀ := compactMultiplicityRepresentation_targetEquivNormalizer
    (V := (↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] S)) (W := S) At Kt
    δ μ₀ (typeBOriginalMiddleProductCompact CL e spin (m + 1) hk a)
    (typeBOriginalRightCompactPullback e spin) hδ T₀
  have ht := typeBOriginalTable_matrixCartan_image C A K CL CR d hker
  let c₀ := typeBSpinOddMiddleMultiplicityEquiv wgt s D t ht
    originalOddCoordinate_ortho originalOddCoordinate_norm
    (typeBCoveredNormalizerRightSpin_vector_general CL CR d ER hxER) FR m hn a ha
  let c₁ : Representation.Equiv
      (normalizerMultiplicityRepresentation D
        (compactNormalizerTypeRestriction
          (F := (↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] S)) At Kt
          (typeBOriginalMiddleProductCompact CL e spin (m + 1) hk a))
        (compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e spin)))
      ((signedSubsetRepresentation («ι» := J) (m + 1)).comp u.toMonoidHom) := by
    rw [typeBOriginalOddMiddle_normalizer_restriction C A K CL CR e d hd ER ho m hn a,
      typeBOriginalOddSpin_normalizer_restriction C A K CL CR e d hd ER ho]
    refine Representation.Equiv.mk c₀.toLinearEquiv fun w ↦ ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    change c₀.toLinearMap.comp _ =
      ((signedSubsetRepresentation («ι» := J) (m + 1))
        (u (QuotientGroup.mk n))).comp c₀.toLinearMap
    rw [hu n]
    exact c₀.toIntertwiningMap.isIntertwining' (QuotientGroup.mk n)
  exact a₀.trans c₁

include hd hker hu hxER hδ T₀ in
/-- Every permitted ordinary positive-degree original exterior-spin type
contains the specified original inducing type. -/
theorem typeBOriginalOddExterior_occurs (k : ℕ)
    (hk : 0 < k) (hk' : 2 * k < Fintype.card J) :
    ∃ f : CompactMultiplicity (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] S)) At Kt δ (typeBOriginalExteriorProductCompact CL e spin k),
      f ≠ 0 := by
  letI := typeBOriginalSignedSubset_nontrivial («J» := J) k (by omega)
  letI := typeBOriginalSignedSubset_nontrivial («J» := J) (Fintype.card J + 1 - k) (by omega)
  exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
    (typeBOriginalOddExteriorMultiplicityEquiv C A K CL CR e d hd hker u hu
      ER hxER ho δ μ₀ hδ T₀ k hk hk')

include hd hker hu hxER hδ T₀ in
/-- Every permitted original middle-Hodge-spin type contains the specified
original inducing type, for either Hodge eigenvalue. -/
theorem typeBOriginalOddMiddle_occurs
    (m : ℕ) (hn : Fintype.card J = 2 * m + 1) (a : ℂ)
    (ha : a * a = (-1 : ℂ)^(m + 1)) :
    let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
      have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
      omega
    ∃ f : CompactMultiplicity (V := (↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] S)) At Kt δ
      (typeBOriginalMiddleProductCompact CL e spin (m + 1) hk a), f ≠ 0 := by
  intro hk
  letI := typeBOriginalSignedSubset_nontrivial («J» := J) (m + 1) (by omega)
  exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
    (typeBOriginalOddMiddleMultiplicityEquiv C A K CL CR e d hd hker u hu
      ER hxER ho δ μ₀ hδ T₀ m hn a ha)

variable [FiniteDimensional ℂ F] [IsIrreducible δ]

/-- The actual degree-zero exterior source has exactly the canonical trivial
multiplicity, after identifying its right spin pullback with the extension. -/
def typeBOriginalOddDegreeZeroMultiplicityEquiv : Representation.Equiv
    (compactMultiplicityRepresentation
      (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] S)) (μ := typeBOriginalExteriorProductCompact CL e spin 0) hδ)
    (Representation.trivial ℂ (N ⧸ D) ℂ) :=
  (compactMultiplicityRepresentationCongr hδ
    ((typeBOriginalDegreeZeroExteriorEquiv CL e spin).trans T₀.symm)).trans
      (typeBOriginalCanonicalMultiplicityEquiv At Kt δ μ₀ hδ)

end OriginalNormalizer

section OriginalRightRows

variable {n : ℕ} {G E L R F V : Type*}
  [Group G] [Group E] [Group L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable [TopologicalSpace (CliffordAlgebra
  (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
  (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Nm" => orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ T)

variable (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
local notation "D" => (At).subgroupOf N
local notation "Np" => (Nm).comap (CL.proj.prodMap CR.proj)
local notation "wp" => typeBSpinProductWeylAction CL CR
local notation "Dp" => (wp).ker
local notation "q" => (MonoidHom.snd L R).comp (Np).subtype
local notation "Γ" => CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := J)).range

variable (e : L × R ≃* C.preimage K)

variable (d : (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E) ≃*
  (orthogonalProductSplitNormalizer (Function.Embedding.inr : (Fin (n + 1)) ↪ Unit ⊕ (Fin (n + 1)))).comap
    (CL.proj.prodMap CR.proj))

variable (hd : ∀ x : ↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E), (d x).val = e.symm ⟨x.val, x.property.1⟩)

variable (hker : (typeBSpinProductWeylAction CL CR).ker.comap d.toMonoidHom = (C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E))

variable (u : (↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E) ⧸ (C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)) ≃* SignedPermutation (Fin (n + 1)))

variable (hu : ∀ x : ↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E), u (QuotientGroup.mk x) = typeBSpinProductWeylAction CL CR (d x))

variable (δ : Representation ℂ ↥(C.preimage A ⊓ C.preimage K) F)

variable (μ₀ : Representation ℂ (C.preimage K) F)

variable (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : C.preimage A ⊓ C.preimage K ≤ C.preimage K)) = δ)

variable (μR : Representation ℂ R F)
variable [IsIrreducible (μR.comp (CR.preimage (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range).subtype)]

variable (T₀ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e μR))

include hd hker hu in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- On the literal original quotient, a trivial-left two-row type has its full
two-row permutation multiplicity inflated through the actual signed action.
The assertion holds for both parities and is reused in the even table. -/
def typeBOriginalRightTwoRowMultiplicityEquiv
    (k : ℕ) (ν : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν) :
    Representation.Equiv
      (compactMultiplicityRepresentation (μ := typeBOriginalRightCompactPullback e ν) hδ)
      ((typeATwoRowFDRep n k).ρ.comp (SemidirectProduct.rightHom.comp u.toMonoidHom)) := by
  let x := compactMultiplicityRepresentation_targetEquivNormalizer At Kt
    δ μ₀ (typeBOriginalRightCompactPullback e ν)
    (typeBOriginalRightCompactPullback e μR) hδ T₀
  have hmap := typeBOriginalTable_coveredCartan_image C A K CL CR d hker
  let qd := QuotientGroup.map D Dp d.toMonoidHom
    ((Subgroup.map_le_iff_le_comap).mp hmap.le)
  let α := ν.comp q
  let β := μR.comp q
  let b := normalizerMultiplicityEquiv_comp_of_map_eq D Dp d.toMonoidHom hmap α β
  let c := Classical.choice (typeBRightCompactTwoRow_fullProductMultiplicity
    CR CL.proj CL.surjective μR k ν a)
  let c' : Representation.Equiv
      ((normalizerMultiplicityRepresentation Dp α β).comp qd)
      ((typeATwoRowFDRep n k).ρ.comp
        (SemidirectProduct.rightHom.comp u.toMonoidHom)) :=
    Representation.Equiv.mk c.toLinearEquiv fun w ↦ by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective w
      change c.toLinearMap.comp _ =
        ((typeATwoRowFDRep n k).ρ (u (QuotientGroup.mk z)).right).comp c.toLinearMap
      rw [hu z]
      exact c.toIntertwiningMap.isIntertwining' (qd (QuotientGroup.mk z))
  have hpull (ρ : Representation ℂ R V) :
      compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e ρ) =
        (ρ.comp q).comp d.toMonoidHom := by
    apply MonoidHom.ext
    intro z
    change ρ (e.symm ⟨z.val, z.property.1⟩).2 = ρ (d z).val.2
    rw [hd z]
  have hν := hpull ν
  have hμ : compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e μR) =
      β.comp d.toMonoidHom := by
    apply MonoidHom.ext
    intro z
    change μR (e.symm ⟨z.val, z.property.1⟩).2 = μR (d z).val.2
    rw [hd z]
  let y := (b).symm.trans c'
  rw [← hν, ← hμ] at y
  exact x.trans y

include hd hker hu hδ T₀ in
/-- The full original two-row multiplicity gives a nonzero Cartan quotient
for every permitted degree, including degree zero. -/
theorem typeBOriginalRightTwoRow_occurs
    (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν) :
    ∃ f : CompactMultiplicity At Kt δ (typeBOriginalRightCompactPullback e ν), f ≠ 0 := by
  letI : IsIrreducible (typeATwoRowFDRep n k).ρ := typeBRightTwoRow_irreducible n k hk
  letI : Nontrivial (Representation.asModule (typeATwoRowFDRep n k).ρ) :=
    IsSimpleModule.nontrivial ℂ[Equiv.Perm (Fin (n + 1))] (Representation.asModule (typeATwoRowFDRep n k).ρ)
  letI : Nontrivial (typeATwoRowFDRep n k) :=
    (Representation.asModuleEquiv (typeATwoRowFDRep n k).ρ).symm.toEquiv.nontrivial
  exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
    (typeBOriginalRightTwoRowMultiplicityEquiv C A K CL CR e d hd hker u hu
      δ μ₀ hδ μR T₀ k ν a)

end OriginalRightRows


end Langlands.RealCoveringGroups
