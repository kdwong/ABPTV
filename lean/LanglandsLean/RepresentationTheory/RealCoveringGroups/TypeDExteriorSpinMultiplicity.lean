import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateMonomialAction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Exterior and spin factors in the covering type D multiplicity

An ordered Clifford product maps the inducing spin space isomorphically
to the target spin space. Its tensor product with the corresponding
exterior basis vector has the signed subset transformation law.
-/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module Representation Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

set_option Elab.async false

section TensorBasis

variable {I U V F G : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]

private def tensorBasisMap (b : Basis I ℂ U) (c : Basis I ℂ V)
    (f : I → F →ₗ[ℂ] G) : (U ⊗[ℂ] F) →ₗ[ℂ] (V ⊗[ℂ] G) :=
  (b.tensorProduct (Module.finBasis ℂ F)).constr ℂ
    (fun p ↦ c p.1 ⊗ₜ[ℂ] f p.1 (Module.finBasis ℂ F p.2))

private theorem tensorBasisMap_tmul (b : Basis I ℂ U) (c : Basis I ℂ V)
    (f : I → F →ₗ[ℂ] G) (i : I) (x : F) :
    tensorBasisMap b c f (b i ⊗ₜ[ℂ] x) = c i ⊗ₜ[ℂ] f i x := by
  let B := Module.finBasis ℂ F
  have h : (tensorBasisMap b c f).comp (TensorProduct.mk ℂ U F (b i)) =
      (TensorProduct.mk ℂ V G (c i)).comp (f i) := by
    apply B.ext
    intro j
    change tensorBasisMap b c f (b i ⊗ₜ[ℂ] B j) = c i ⊗ₜ[ℂ] f i (B j)
    rw [← Basis.tensorProduct_apply b B i j]
    exact (b.tensorProduct B).constr_basis ℂ _ (i, j)
  exact LinearMap.congr_fun h x

private def tensorBasisEquiv (b : Basis I ℂ U) (c : Basis I ℂ V)
    (f : I → F ≃ₗ[ℂ] G) : (U ⊗[ℂ] F) ≃ₗ[ℂ] (V ⊗[ℂ] G) := by
  let L := tensorBasisMap b c (fun i ↦ (f i).toLinearMap)
  let R := tensorBasisMap c b (fun i ↦ (f i).symm.toLinearMap)
  have hl : R.comp L = LinearMap.id := by
    apply (b.tensorProduct (Module.finBasis ℂ F)).ext
    rintro ⟨i, j⟩
    simp only [Basis.tensorProduct_apply', LinearMap.comp_apply, L, R, tensorBasisMap_tmul,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply]
  have hr : L.comp R = LinearMap.id := by
    apply (c.tensorProduct (Module.finBasis ℂ G)).ext
    rintro ⟨i, j⟩
    simp only [Basis.tensorProduct_apply', LinearMap.comp_apply, L, R, tensorBasisMap_tmul,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
  exact LinearEquiv.ofLinear L R hr hl

private theorem tensorBasisEquiv_tmul (b : Basis I ℂ U) (c : Basis I ℂ V)
    (f : I → F ≃ₗ[ℂ] G) (i : I) (x : F) :
    tensorBasisEquiv b c f (b i ⊗ₜ[ℂ] x) = c i ⊗ₜ[ℂ] f i x :=
  tensorBasisMap_tmul b c (fun i ↦ (f i).toLinearMap) i x

end TensorBasis

section TensorEigenspace

variable {U F : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F]

private def tensorRightCoordinates (U : Type*) [AddCommGroup U] [Module ℂ U] :
    (U ⊗[ℂ] F) ≃ₗ[ℂ] (Fin (finrank ℂ F) → U) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ U) (Module.finBasis ℂ F).equivFun).trans
    (TensorProduct.piScalarRight ℂ ℂ U _)

private theorem tensorRightCoordinates_map {U' : Type*} [AddCommGroup U'] [Module ℂ U']
    (f : U →ₗ[ℂ] U') (v : U ⊗[ℂ] F) (i : Fin (finrank ℂ F)) :
    tensorRightCoordinates U' (TensorProduct.map f LinearMap.id v) i =
      f (tensorRightCoordinates U v i) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tensorRightCoordinates, TensorProduct.piScalarRightHom_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Tensoring an eigenspace with a finite-dimensional vector space gives
the corresponding eigenspace of the tensor product operator. -/
private def tensorEigenspaceEquiv (D : Module.End ℂ U) (a : ℂ) :
    (D.eigenspace a ⊗[ℂ] F) ≃ₗ[ℂ]
      Module.End.eigenspace (TensorProduct.map D (LinearMap.id : Module.End ℂ F)) a := by
  let S := D.eigenspace a
  let U' := ↥(Module.End.eigenspace (TensorProduct.map D (LinearMap.id : Module.End ℂ F)) a)
  let ι := TensorProduct.map S.subtype (LinearMap.id : Module.End ℂ F)
  have h (v : U ⊗[ℂ] F) : v ∈ Module.End.eigenspace (TensorProduct.map D
      (LinearMap.id : Module.End ℂ F)) a ↔ ∀ i, tensorRightCoordinates U v i ∈ S := by
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · intro hv i
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← tensorRightCoordinates_map D v i, hv, map_smul, Pi.smul_apply]
    · intro hv
      apply (tensorRightCoordinates U).injective
      funext i
      rw [tensorRightCoordinates_map D v i, map_smul, Pi.smul_apply]
      exact Module.End.mem_eigenspace_iff.mp (hv i)
  let j : (S ⊗[ℂ] F) →ₗ[ℂ] U' := ι.codRestrict _ <| fun v ↦ (h (ι v)).mpr <| fun i ↦ by
    rw [tensorRightCoordinates_map]
    exact (tensorRightCoordinates S v i).property
  refine LinearEquiv.ofBijective j ⟨?_, ?_⟩
  · intro x y he
    apply (tensorRightCoordinates S).injective
    funext i
    apply Subtype.ext
    change S.subtype (tensorRightCoordinates S x i) =
      S.subtype (tensorRightCoordinates S y i)
    rw [← tensorRightCoordinates_map S.subtype x i, ← tensorRightCoordinates_map S.subtype y i]
    exact congrArg (fun z : U' ↦ tensorRightCoordinates U z.val i) he
  · intro v
    let f (i : Fin (finrank ℂ F)) : S :=
      ⟨tensorRightCoordinates U v.val i, (h v.val).mp v.property i⟩
    refine ⟨(tensorRightCoordinates S).symm f, Subtype.ext ?_⟩
    apply (tensorRightCoordinates U).injective
    funext i
    change tensorRightCoordinates U (ι ((tensorRightCoordinates S).symm f)) i = _
    rw [tensorRightCoordinates_map, LinearEquiv.apply_symm_apply]
    rfl

@[simp] private theorem tensorEigenspaceEquiv_val (D : Module.End ℂ U) (a : ℂ)
    (v : D.eigenspace a ⊗[ℂ] F) :
    (tensorEigenspaceEquiv D a v).val = TensorProduct.map (D.eigenspace a).subtype LinearMap.id v := rfl

attribute [irreducible] tensorEigenspaceEquiv

private theorem tensorInclusion_action {V V' M : Type*}
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    [AddCommMonoid M] [Module ℂ M] (j : V' →ₗ[ℂ] V) (A : Module.End ℂ V')
    (B : Module.End ℂ V) (C : Module.End ℂ M) (hj : j.comp A = B.comp j)
    (y : V' ⊗[ℂ] M) :
    TensorProduct.map j LinearMap.id (TensorProduct.map A C y) =
      TensorProduct.map B C (TensorProduct.map j LinearMap.id y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply] using
      congrArg (· ⊗ₜ[ℂ] C v) (LinearMap.congr_fun hj u)
  | add u v hu hv => simp only [map_add, hu, hv]

private def scalarIntertwiningEigenspaceEquiv {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ U) (B : Module.End ℂ V) (T : U ≃ₗ[ℂ] V)
    (a t c : ℂ) (hc : c ≠ 0) (ha : a = c * t)
    (hT : ∀ x, B (T x) = c • T (A x)) : A.eigenspace t ≃ₗ[ℂ] B.eigenspace a := by
  have ht (x : U) : x ∈ A.eigenspace t ↔ T x ∈ B.eigenspace a := by
    simp only [Module.End.mem_eigenspace_iff]
    rw [hT, ha, mul_smul]
    constructor
    · intro hx
      rw [hx, map_smul]
    · intro hx
      apply T.injective
      rw [map_smul]
      exact smul_right_injective _ hc hx
  exact
    { toFun := fun x ↦ ⟨T x.val, (ht x.val).mp x.property⟩
      invFun := fun y ↦ ⟨T.symm y.val, (ht (T.symm y.val)).mpr (by
        rw [T.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (T.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (T.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add T x.val y.val)
      map_smul' := fun z x ↦ Subtype.ext (map_smul T z x.val) }

@[simp] private theorem scalarIntertwiningEigenspaceEquiv_val
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ U) (B : Module.End ℂ V) (T : U ≃ₗ[ℂ] V)
    (a t c : ℂ) (hc : c ≠ 0) (ha : a = c * t)
    (hT : ∀ x, B (T x) = c • T (A x)) (x : A.eigenspace t) :
    (scalarIntertwiningEigenspaceEquiv A B T a t c hc ha hT x).val = T x.val := rfl

attribute [irreducible] scalarIntertwiningEigenspaceEquiv

end TensorEigenspace

variable {J : Type} {N F S : Type*} [Fintype J] [LinearOrder J] [Group N]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "W" => evenSignedPermutation (ι := J)
local notation "X[" k "]" => powersetCard J k
local notation "e[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ J)
local notation "b[" k "]" => Pi.basisFun ℂ (powersetCard J k)

private def exteriorLeftProjection (p : N →* Nₘ) : N →* K :=
  (MonoidHom.fst K K).comp ((Nₘ).subtype.comp p)

private def coveredTypeDWeyl (p : N →* Nₘ) : N →* W :=
  (typeD_splitWeylAction (J := J)).comp p

private theorem signedSubset_on_basis (k : ℕ) (w : SignedPermutation J) (I : X[k]) :
    signedSubsetRepresentation k w (b[k] I) =
      subsetSign w.left (subsetPermutation k w.right I).val •
        b[k] (subsetPermutation k w.right I) := by
  classical
  funext L
  by_cases h : L = subsetPermutation k w.right I
  · subst L
    simp [Pi.basisFun_apply]
  · have h' : (subsetPermutation k w.right).symm L ≠ I := fun he ↦
      h ((Equiv.symm_apply_eq _).mp he)
    simp [Pi.basisFun_apply, Pi.single_apply, h, h']

set_option quotPrecheck false in
set_option maxHeartbeats 2000000 in
/-- The exterior and Clifford reordering signs cancel. The restriction
of the mixed compact representation is the signed subset action
tensored with the extending spin type. The specified linear maps are
the Clifford products on the two spin spaces. -/
def typeDExteriorSpinNormalizerTensorEquiv (k : ℕ) (p : N →* Nₘ)
    (μ : Representation ℂ N F) (τ : Representation ℂ N S)
    (A : X[k] → F ≃ₗ[ℂ] S)
    (hA : ∀ g : N, ∃ (π : Equiv.Perm J) (d c : J → ℤˣ),
      (∀ i j, (p g).val.1.val i j = if i = π j then ((d j : ℤ) : ℝ) else 0) ∧
      (∀ i j, (p g).val.2.val i j = if i = π j then ((c j : ℤ) : ℝ) else 0) ∧
      ∀ I : X[k], ∃ ε : ℤˣ,
        (∀ (u : J → ℂ) (B : Module.End ℂ (J → ℂ)),
          (∀ i, B (Pi.basisFun ℂ J i) = u i • Pi.basisFun ℂ J (π i)) →
          exteriorPower.map k B (e[k] I) =
            ((∏ i ∈ I.val, u i) * ((ε : ℤ) : ℂ)) •
              e[k] (subsetPermutation k π I)) ∧
        ∀ v : F, τ g (A I v) =
          (subsetSign c I.val * ((ε : ℤ) : ℂ)) •
            A (subsetPermutation k π I) (μ g v)) :
    Representation.Equiv
      (Representation.tprod ((signedSubsetRepresentation k).comp
        ((W).subtype.comp (coveredTypeDWeyl p))) μ)
      (Representation.tprod ((compactExteriorPowerRepresentation (ι := J) k).comp
        (exteriorLeftProjection p)) τ) := by
  classical
  let T := tensorBasisEquiv b[k] e[k] A
  refine Representation.Equiv.mk T ?_
  intro g
  apply (b[k].tensorProduct (Module.finBasis ℂ F)).ext
  rintro ⟨I, j⟩
  obtain ⟨π, d, c, hd, hc, hA'⟩ := hA g
  obtain ⟨ε, hε, hspin⟩ := hA' I
  let w := (coveredTypeDWeyl p g).val
  have hw : w = ⟨fun i ↦ d (π.symm i) * c (π.symm i), π⟩ :=
    orthogonalProductSplitWeylAction_eq_of_signedColumns _ (p g) π d c hd hc
  let I' := subsetPermutation k π I
  have hsign : subsetSign w.left I'.val = subsetSign (d * c) I.val := by
    rw [hw]
    change (∏ i ∈ I.val.map π.toEmbedding,
      (((d (π.symm i) * c (π.symm i) : ℤˣ) : ℤ) : ℂ)) = _
    rw [Finset.prod_map]
    simp [subsetSign, Pi.mul_apply]
  let B := ((p g).val.1.val.map (algebraMap ℝ ℂ)).toLin'
  have hB (i : J) : B (Pi.basisFun ℂ J i) = ((d i : ℤ) : ℂ) •
      Pi.basisFun ℂ J (π i) := by
    funext l
    rw [Pi.basisFun_apply]
    change (((p g).val.1.val.map (algebraMap ℝ ℂ)).toLin' (Pi.single i 1)) l = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, hd]
    by_cases h : l = π i <;> simp [h, Pi.basisFun_apply, Pi.single_apply]
  have hleft : (compactExteriorPowerRepresentation (ι := J) k)
      (exteriorLeftProjection p g) (e[k] I) =
      (subsetSign d I.val * ((ε : ℤ) : ℂ)) • e[k] I' := hε _ B hB
  have hright := hspin (Module.finBasis ℂ F j)
  have hε₂ : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or ε with he | he <;> norm_num [he]
  let v := Module.finBasis ℂ F j
  simp only [Basis.tensorProduct_apply', LinearMap.comp_apply,
    Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply]
  change T ((signedSubsetRepresentation k w (b[k] I)) ⊗ₜ[ℂ] μ g v) =
    TensorProduct.map _ (τ g) (T (b[k] I ⊗ₜ[ℂ] v))
  have hwI : subsetPermutation k w.right I = I' := by rw [hw]
  rw [signedSubset_on_basis, hwI, hsign, ← TensorProduct.smul_tmul', map_smul,
    tensorBasisEquiv_tmul, tensorBasisEquiv_tmul, TensorProduct.map_tmul, hleft, hright,
    TensorProduct.smul_tmul_smul, mul_mul_mul_comm, hε₂, mul_one, subsetSign_mul]

section CliffordRealization

variable [Module ℝ F] [IsScalarTower ℝ ℂ F]
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)

/-- The mixed normalizer tensor equivalence with the coefficient maps
given by actual products in the Clifford algebra. -/
theorem exists_typeDExteriorSpinCliffordTensorEquiv (hs : s ≠ 0) (k : ℕ) (j : J)
    (p : N →* Nₘ) (i : N →* spinGroup Q)
    (hi : ∀ g, (p g).val.2.val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (i g) : Module.End ℝ (J → ℝ)))
    (ρ : CliffordAlgebra.even Q →ₐ[ℝ] Module.End ℂ F) :
    let a := (-1 : ℝ) ^ k
    let u := spinDegreeCorrectionUnit s hs j k
    let hu := spinDegreeCorrectionUnit_involute s hs j k
    let μ := (ρ.toMonoidHom.comp evenCliffordSpinInclusion).comp i
    let τ := (cliffordConjugatedSpinRepresentation ρ u a (spinDegreeSign_sq k) hu).comp i
    let A (I : X[k]) := cliffordMonomialSpinMap ρ u a (spinDegreeSign_sq k) hu
      (spinCoordinateCliffordMonomial s hs I.val)
      (by simpa only [powersetCard.card_eq I] using
        spinCoordinateCliffordMonomial_involute s hs I.val)
    ∃ T : Representation.Equiv
      (Representation.tprod ((signedSubsetRepresentation k).comp
        ((W).subtype.comp (coveredTypeDWeyl p))) μ)
      (Representation.tprod ((compactExteriorPowerRepresentation (ι := J) k).comp
        (exteriorLeftProjection p)) τ),
      ∀ I v, T (b[k] I ⊗ₜ[ℂ] v) = e[k] I ⊗ₜ[ℂ] A I v := by
  intro a u hu μ τ A
  have hc : ∀ g : N, ∃ (π : Equiv.Perm J) (d c : J → ℤˣ),
      (∀ l m, (p g).val.1.val l m = if l = π m then ((d m : ℤ) : ℝ) else 0) ∧
      (∀ l m, (p g).val.2.val l m = if l = π m then ((c m : ℤ) : ℝ) else 0) ∧
      ∀ I : X[k], ∃ ε : ℤˣ,
        (∀ (r : J → ℂ) (B : Module.End ℂ (J → ℂ)),
          (∀ l, B (Pi.basisFun ℂ J l) = r l • Pi.basisFun ℂ J (π l)) →
          exteriorPower.map k B (e[k] I) =
            ((∏ l ∈ I.val, r l) * ((ε : ℤ) : ℂ)) • e[k] (subsetPermutation k π I)) ∧
        ∀ v : F, τ g (A I v) =
          (subsetSign c I.val * ((ε : ℤ) : ℂ)) • A (subsetPermutation k π I) (μ g v) := by
    intro g
    obtain ⟨π, d, c, hL, hR⟩ :=
      (orthogonalProduct_mem_splitNormalizer_iff _ (p g).val).mp (p g).property
    refine ⟨π, d, c, hL, hR, fun I ↦ ?_⟩
    have hright (l : J) : (spinVectorAction Q (i g) : Module.End ℝ (J → ℝ)) (Pi.basisFun ℝ J l) =
        ((c l : ℤ) : ℝ) • Pi.basisFun ℝ J (π l) := by
      funext m
      simp only [Pi.basisFun_apply]
      rw [← LinearMap.toMatrixAlgEquiv'_apply, ← hi, hR]
      by_cases h : m = π l
      · simp [Pi.basisFun_apply, Pi.single_apply, h]
      · simp [Pi.basisFun_apply, Pi.single_apply, h, Ne.symm h]
    obtain ⟨ε, hε, hspin⟩ := spinCoordinateClifford_signedColumns s hs (i g) π c k I hright
    refine ⟨ε, hε, fun v ↦ ?_⟩
    let I' := subsetPermutation k π I
    let x := spinCoordinateCliffordMonomial s hs I.val
    let y := spinCoordinateCliffordMonomial s hs I'.val
    have hx : involute (x : CliffordAlgebra Q) = a • (x : CliffordAlgebra Q) := by
      simpa only [a, x, powersetCard.card_eq I] using
        spinCoordinateCliffordMonomial_involute s hs I.val
    have hy : involute (y : CliffordAlgebra Q) = a • (y : CliffordAlgebra Q) := by
      simpa only [a, y, powersetCard.card_eq I'] using
        spinCoordinateCliffordMonomial_involute s hs I'.val
    have h := cliffordMonomialSpinMap_covariance ρ u a (spinDegreeSign_sq k) hu
      (i g) x y hx hy _ hspin v
    have hcast : algebraMap ℝ ℂ ((∏ l ∈ I.val, ((c l : ℤ) : ℝ)) * ((ε : ℤ) : ℝ)) =
        subsetSign c I.val * ((ε : ℤ) : ℂ) := by
      simp [subsetSign]
    rw [← hcast, algebraMap_smul]
    exact h
  let T := typeDExteriorSpinNormalizerTensorEquiv k p μ τ A hc
  refine ⟨T, fun I v ↦ ?_⟩
  change tensorBasisEquiv b[k] e[k] A (b[k] I ⊗ₜ[ℂ] v) = _
  exact tensorBasisEquiv_tmul b[k] e[k] A I v

end CliffordRealization

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 200000 in
/-- The mixed tensor equivalence restricts to the prescribed Hodge and
complement eigenspaces. The factor relating the two operators is determined
on the signed subset basis. -/
def typeDExteriorSpinMiddleNormalizerTensorEquiv (k : ℕ) (h : 2 * k = Fintype.card J)
    (p : N →* Nₘ) (μ : Representation ℂ N F) (τ : Representation ℂ N S)
    (a t c : ℂ) (hc : c ≠ 0) (ha : a = c * t)
    (T : Representation.Equiv
      (Representation.tprod ((signedSubsetRepresentation k).comp
        ((W).subtype.comp (coveredTypeDWeyl p))) μ)
      (Representation.tprod ((compactExteriorPowerRepresentation (ι := J) k).comp
        (exteriorLeftProjection p)) τ))
    (hT : ∀ x : (X[k] → ℂ) ⊗[ℂ] F,
      TensorProduct.map (orthogonalHodgeOperator (ι := J) k)
        (LinearMap.id : Module.End ℂ S) (T x) =
      c • T (TensorProduct.map (middleSubsetComplementOperator (ι := J) k h)
        (LinearMap.id : Module.End ℂ F) x)) :
    Representation.Equiv
      (Representation.tprod ((evenSignedSubsetEigenspace (ι := J) k h t).toRepresentation.comp
        (coveredTypeDWeyl p)) μ)
      (Representation.tprod ((compactMiddleExteriorEigenspace (J := J) k h a).toRepresentation.comp
        (exteriorLeftProjection p)) τ) := by
  letI : AddCommGroup ((X[k] → ℂ) ⊗[ℂ] F) := TensorProduct.addCommGroup
  letI : AddCommGroup ((⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] S) := TensorProduct.addCommGroup
  let D₁ : Module.End ℂ (X[k] → ℂ) := middleSubsetComplementOperator (ι := J) k h
  let D₂ : Module.End ℂ (⋀[ℂ]^k (J → ℂ)) := orthogonalHodgeOperator (ι := J) k
  let A₁ : Module.End ℂ ((X[k] → ℂ) ⊗[ℂ] F) :=
    TensorProduct.map D₁ (LinearMap.id : Module.End ℂ F)
  let A₂ : Module.End ℂ ((⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] S) :=
    TensorProduct.map D₂ (LinearMap.id : Module.End ℂ S)
  have hT' (x : (X[k] → ℂ) ⊗[ℂ] F) : A₂ (T x) = c • T (A₁ x) := hT x
  let L : ((X[k] → ℂ) ⊗[ℂ] F) ≃ₗ[ℂ] ((⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] S) :=
    T.toLinearEquiv
  let R : A₁.eigenspace t ≃ₗ[ℂ] A₂.eigenspace a :=
    scalarIntertwiningEigenspaceEquiv
      (U := (X[k] → ℂ) ⊗[ℂ] F) (V := (⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] S)
      A₁ A₂ L a t c hc ha hT'
  let E₁ : (D₁.eigenspace t ⊗[ℂ] F) ≃ₗ[ℂ] A₁.eigenspace t :=
    tensorEigenspaceEquiv (F := F) D₁ t
  let E₂ : (D₂.eigenspace a ⊗[ℂ] S) ≃ₗ[ℂ] A₂.eigenspace a :=
    tensorEigenspaceEquiv (F := S) D₂ a
  let E := E₁.trans (R.trans E₂.symm)
  let σ : Representation ℂ N (X[k] → ℂ) :=
    (signedSubsetRepresentation k).comp ((W).subtype.comp (coveredTypeDWeyl p))
  let σ' : Representation ℂ N (D₁.eigenspace t) :=
    (evenSignedSubsetEigenspace (ι := J) k h t).toRepresentation.comp (coveredTypeDWeyl p)
  let υ : Representation ℂ N (⋀[ℂ]^k (J → ℂ)) :=
    (compactExteriorPowerRepresentation (ι := J) k).comp (exteriorLeftProjection p)
  let υ' : Representation ℂ N (D₂.eigenspace a) :=
    (compactMiddleExteriorEigenspace (J := J) k h a).toRepresentation.comp (exteriorLeftProjection p)
  refine Representation.Equiv.mk E ?_
  intro g
  apply LinearMap.ext
  intro x
  let y : D₁.eigenspace t ⊗[ℂ] F := x
  change E (TensorProduct.map (σ' g) (μ g) y) =
    TensorProduct.map (υ' g) (τ g) (E y)
  apply E₂.injective
  apply Subtype.ext
  have hL (z : D₁.eigenspace t ⊗[ℂ] F) : (E₁ (TensorProduct.map (σ' g) (μ g) z)).val =
      TensorProduct.map (σ g) (μ g) (E₁ z).val := by
    dsimp only [E₁]
    rw [tensorEigenspaceEquiv_val (F := F) D₁ t,
      tensorEigenspaceEquiv_val (F := F) D₁ t]
    exact tensorInclusion_action (D₁.eigenspace t).subtype (σ' g) (σ g) (μ g) rfl z
  have hR (z : D₂.eigenspace a ⊗[ℂ] S) : (E₂ (TensorProduct.map (υ' g) (τ g) z)).val =
      TensorProduct.map (υ g) (τ g) (E₂ z).val := by
    dsimp only [E₂]
    rw [tensorEigenspaceEquiv_val (F := S) D₂ a,
      tensorEigenspaceEquiv_val (F := S) D₂ a]
    exact tensorInclusion_action (D₂.eigenspace a).subtype (υ' g) (υ g) (τ g) rfl z
  have hx (y : _) : (E₂ (E y)).val = T (E₁ y).val := by
    change (E₂ (E₂.symm (R (E₁ y)))).val = _
    rw [E₂.apply_symm_apply]
    exact scalarIntertwiningEigenspaceEquiv_val A₁ A₂ T.toLinearEquiv a t c hc ha hT' (E₁ y)
  rw [hR, hx, hx, hL]
  exact T.toIntertwiningMap.isIntertwining _ _ g (E₁ y).val

private theorem middleSubsetComplementOperator_on_basis (k : ℕ) (h : 2 * k = Fintype.card J)
    (I : X[k]) : middleSubsetComplementOperator k h (b[k] I) = b[k] (middleSubsetComplement k h I) := by
  funext L
  change b[k] I (middleSubsetComplement k h L) = b[k] (middleSubsetComplement k h I) L
  have hh : middleSubsetComplement k h (middleSubsetComplement k h I) = I :=
    by
      apply Subtype.ext
      ext j
      simp only [middleSubsetComplement, Set.powersetCard.coe_compl,
        Finset.mem_compl, not_not]
  have he : middleSubsetComplement k h L = I ↔ L = middleSubsetComplement k h I := by
    constructor
    · intro he
      exact (middleSubsetComplement k h).injective (he.trans hh.symm)
    · intro he
      rw [he, hh]
  simp only [Pi.basisFun_apply, Pi.single_apply]
  simp only [he]

/-- The scalar identity on the Clifford monomials gives the conjugation
identity of the Hodge and complement operators on the full tensor spaces. -/
theorem typeDExteriorSpin_hodgeIntertwines (k : ℕ) (h : 2 * k = Fintype.card J)
    (A : X[k] → F ≃ₗ[ℂ] S) (c : ℂ)
    (hA : ∀ I v, orthogonalHodgeSign (by omega : k + k = Fintype.card J) I • A I v =
      c • A (middleSubsetComplement k h I) v)
    (T : ((X[k] → ℂ) ⊗[ℂ] F) →ₗ[ℂ] ((⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] S))
    (hT : ∀ I v, T (b[k] I ⊗ₜ[ℂ] v) = e[k] I ⊗ₜ[ℂ] A I v) (x : _) :
    TensorProduct.map (orthogonalHodgeOperator k) LinearMap.id (T x) =
      c • T (TensorProduct.map (middleSubsetComplementOperator k h) LinearMap.id x) := by
  have he : (TensorProduct.map (orthogonalHodgeOperator k) LinearMap.id).comp T =
      c • (T.comp (TensorProduct.map (middleSubsetComplementOperator k h) LinearMap.id)) := by
    apply (b[k].tensorProduct (Module.finBasis ℂ F)).ext
    rintro ⟨I, i⟩
    simp only [Basis.tensorProduct_apply', LinearMap.comp_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, hT, middleSubsetComplementOperator_on_basis,
      orthogonalHodgeOperator_basis (by omega : k + k = Fintype.card J)]
    have hcomp : powersetCard.compl (by omega : k + k = Fintype.card J) I =
        middleSubsetComplement k h I := by
      apply Subtype.ext
      ext j
      simp only [middleSubsetComplement, Set.powersetCard.coe_compl, Finset.mem_compl]
    rw [TensorProduct.smul_tmul, hA, hcomp, TensorProduct.tmul_smul]
  exact LinearMap.congr_fun he x

/-- The volume character on the inducing half-spin space gives the scalar
of the Hodge operator on a complemented subset. -/
theorem typeDExteriorSpin_hodgeScalar (k : ℕ) (η : ℂ) (hη : η * η = 1) :
    (-1 : ℂ) ^ (k * (k + 1) / 2) * (((-Complex.I) ^ k) * η)⁻¹ =
      (((-1 : ℂ) ^ (k * (k - 1) / 2)) * (-Complex.I) ^ k) * η := by
  have hk : k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ k =>
        have h : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
        rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have hη₀ : η ≠ 0 := by
    intro h
    simp [h] at hη
  have hI₀ : (-Complex.I) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  apply mul_right_cancel₀ (mul_ne_zero hI₀ hη₀)
  rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hI₀ hη₀), mul_one, hk, pow_add]
  calc
    (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k =
        (-1 : ℂ) ^ (k * (k - 1) / 2) * (((-Complex.I) ^ k * (-Complex.I) ^ k) * (η * η)) := by
          rw [hη, mul_one, ← mul_pow]
          simp [Complex.I_mul_I]
    _ = ((-1 : ℂ) ^ (k * (k - 1) / 2) * (-Complex.I) ^ k) * η *
        ((-Complex.I) ^ k * η) := by ring

end Langlands.RealCoveringGroups
