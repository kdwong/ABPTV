import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMatrixHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSphericalPhaseWeights

/-! # Phase weights of the compact symplectic mixed exterior tensor -/

noncomputable section

open Matrix Module Set
open scoped BigOperators TensorProduct Manifold ContDiff MonoidAlgebra

namespace Langlands.RealCoveringGroups

variable {ι : Type} [Fintype ι] [LinearOrder ι]

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "C" => (symplecticOrthogonalComplexMatrix (ι := ι))
local notation "Q" => (typeCConjugateComplexMatrix (ι := ι))
local notation "β" => (typeCCompactCoordinatePhase (ι := ι))
local notation "b[" j "]" => Basis.tensorProduct
  (Basis.exteriorPower j (Pi.basisFun ℂ ι)) (Basis.exteriorPower j (Pi.basisFun ℂ ι))

local instance mixedHighestWeightTensorModule (j : ℕ) : Module ℂ V[j] := TensorProduct.instModule
local instance mixedHighestWeightTensorAddCommGroup (j : ℕ) : AddCommGroup V[j] := Module.addCommMonoidToAddCommGroup ℂ

omit [Fintype ι] in
/-- The sum of a coordinate indicator over an exterior subset is its membership indicator. -/
theorem typeC_sum_coordinateIndicator (j : ℕ) (p : ι) (S : powersetCard ι j) :
    (∑ i, if powersetCard.ofFinEmbEquiv.symm S i = p then (1 : ℤ) else 0) =
      if p ∈ S.val then 1 else 0 := by
  classical
  let e := powersetCard.ofFinEmbEquiv.symm S
  change (∑ i, if e i = p then (1 : ℤ) else 0) = _
  by_cases hp : p ∈ S.val
  · obtain ⟨i, hi⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S p).mpr hp
    change e i = p at hi
    rw [if_pos hp, ← hi]
    simp only [e.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have hn (i : Fin j) : e i ≠ p := fun h ↦
      hp ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S p).mp ⟨i,h⟩)
    simp [hn, hp]

/-- The conjugate defining action negates the weight of a coordinate phase. -/
theorem typeC_conjugateCoordinatePhase_weight (p : ι) (t : ℝ) (i : ι) :
    (Q (β p t)).toLin' (Pi.basisFun ℂ ι i) =
      Complex.exp (((-(if i = p then (1 : ℤ) else 0) : ℤ) : ℂ) *
        Complex.I * (t : ℂ)) • Pi.basisFun ℂ ι i := by
  have h := typeCCoordinateRotation_weights p t i
  change (C (β p t)).toLin' (Pi.basisFun ℂ ι i) = _ at h
  have hc := congrArg (fun v : ι → ℂ ↦ fun a ↦ (starRingEnd ℂ) (v a)) h
  have hreal (a : ι) : (starRingEnd ℂ) (Pi.basisFun ℂ ι i a) = Pi.basisFun ℂ ι i a := by
    by_cases ha : a = i <;> simp [Pi.basisFun_apply, ha]
  funext a
  have he := congrFun hc a
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, map_sum] at he
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, hreal, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal, map_intCast] at he
  change ∑ j, (starRingEnd ℂ) (C (β p t) a j) * (Pi.basisFun ℂ ι i) j = _
  rw [he]
  simp [mul_neg, neg_mul, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- A mixed exterior basis tensor has phase weight equal to the indicator
of the second subset minus the indicator of the first subset.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_apply_phase_basis (j : ℕ)
    (S T : powersetCard ι j) (p : ι) (t : ℝ) :
    symplecticCompactMixedExteriorTensorRepresentation j (β p t) (b[j] (S,T)) =
      Complex.exp ((-Complex.I * ((((if p ∈ T.val then (1 : ℤ) else 0) -
        (if p ∈ S.val then 1 else 0)) : ℤ) : ℂ)) * (t : ℂ)) • b[j] (S,T) := by
  let m (i : ι) : ℤ := if i = p then 1 else 0
  have h := exteriorTensorProduct_eigenbasis_of_diagonal_curves j
    (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) (C (β p t)).toLin' (Q (β p t)).toLin'
    m (-m) t (typeCCoordinateRotation_weights p t) (typeC_conjugateCoordinatePhase_weight p t) (S,T)
  dsimp only [Pi.neg_apply] at h
  rw [Finset.sum_neg_distrib, typeC_sum_coordinateIndicator, typeC_sum_coordinateIndicator] at h
  change TensorProduct.map (exteriorPower.map j (C (β p t)).toLin')
    (exteriorPower.map j (Q (β p t)).toLin') (b[j] (S,T)) = _
  rw [h]
  congr 2
  push_cast
  ring

/-- The mixed exterior basis tensor indexed by disjoint subsets belongs
to the contraction kernel.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_basis_mem_contractionKer (k : ℕ)
    (S T : powersetCard ι (k + 1)) (h : Disjoint S.val T.val) :
    b[k+1] (S,T) ∈ (typeC_mixedExteriorTensorContraction k).ker := by
  apply (Representation.IntertwiningMap.mem_ker _ _ _ _).mpr
  let x (i : Fin (k+1)) := Pi.basisFun ℂ ι (powersetCard.ofFinEmbEquiv.symm S i)
  let y (i : Fin (k+1)) := Pi.basisFun ℂ ι (powersetCard.ofFinEmbEquiv.symm T i)
  rw [Basis.tensorProduct_apply', exteriorPower.basis_apply, exteriorPower.basis_apply]
  change exteriorPowerContraction (dotProductBilin ℂ ℂ) k
    (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k+1) y) = 0
  rw [exteriorPowerContraction_ιMulti_tmul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hS := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨i,rfl⟩
  have hT := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨j,rfl⟩
  have hne : powersetCard.ofFinEmbEquiv.symm S i ≠ powersetCard.ofFinEmbEquiv.symm T j :=
    fun he ↦ Finset.disjoint_left.mp h hS (he.symm ▸ hT)
  simp [x, y, dotProductBilin, Pi.basisFun_apply, hne]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]

local instance mixedHighestWeightTensorRealModule (j : ℕ) : Module ℝ V[j] := Module.restrictScalars ℝ ℂ V[j]
local instance mixedHighestWeightTensorScalarTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] := IsScalarTower.restrictScalars ℝ ℂ V[j]

set_option backward.isDefEq.respectTransparency false in
/-- The actual differential of a coordinate phase has the weight of the
mixed exterior basis tensor.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_differential_phase_basis (j : ℕ)
    (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j))
    (p : ι) (hp : ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p)) (S T : powersetCard ι j) :
    let m : ℤ := (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0)
    finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) (b[j] (S,T)) =
        (-Complex.I * (m : ℂ)) • b[j] (S,T) := by
  let := hV
  intro m
  let v := b[j] (S,T)
  let e := (Module.finBasis ℂ V[j]).equivFun
  let ρ := symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j
  have hd := orbit_hasDerivAt_zero hV ρ hρ e (β p) hp (typeCCompactCoordinatePhase_zero p) v
  let c : ℂ := -Complex.I * (m : ℂ)
  have hf : (fun t ↦ e (ρ (β p t) v)) = fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) • e v := by
    funext t
    rw [show ρ (β p t) v = Complex.exp (c * (t : ℂ)) • v from
      typeC_mixedExteriorTensor_apply_phase_basis j S T p t, map_smul]
  rw [hf] at hd
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) c 0 := by
    simpa using (ht.const_mul c).cexp
  apply e.injective
  rw [map_smul]
  exact hd.unique (hc.smul_const (e v))

set_option backward.isDefEq.respectTransparency false in
private theorem mixedExteriorTensor_weight_of_nonzero_coefficient (j : ℕ)
    (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j))
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p))
    (m : ι → ℤ) (v : V[j])
    (he : ∀ p, finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) v = (-Complex.I * (m p : ℂ)) • v)
    (S T : powersetCard ι j) (hST : b[j].repr v (S,T) ≠ 0) :
    ∀ p, m p = (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0) := by
  let b := b[j]
  intro p
  let D := finiteRepresentationDifferential hV _ hρ
    (rootCompactGenerator (β p) (typeCCompactCoordinatePhase_zero p))
  let c : ℤ := (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0)
  have hcoord : (b.coord (S,T)).comp D = (-Complex.I * (c : ℂ)) • b.coord (S,T) := by
    apply b.ext
    intro a
    rcases a with ⟨U,W⟩
    rw [LinearMap.comp_apply, show D (b (U,W)) = _ from
      typeC_mixedExteriorTensor_differential_phase_basis j hV hρ p (hs p) U W, map_smul,
      LinearMap.smul_apply]
    by_cases h : (U,W) = (S,T)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · have hz : b.coord (S,T) (b (U,W)) = 0 := by simp [Basis.coord_apply, Ne.symm h]
      rw [hz, smul_zero, smul_zero]
  have hv' := congrArg (b.coord (S,T)) (he p)
  change ((b.coord (S,T)).comp D) v = _ at hv'
  rw [hcoord, LinearMap.smul_apply, map_smul] at hv'
  have hc := mul_right_cancel₀ hST hv'
  have hc' := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hc
  exact Int.cast_injective hc'.symm

set_option backward.isDefEq.respectTransparency false in
/-- A simultaneous phase eigenvector with a weight outside the mixed
exterior basis weights vanishes. -/
private theorem mixedExteriorTensor_exists_basis_weight (j : ℕ)
    (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j))
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p))
    (m : ι → ℤ) (v : V[j]) (hv : v ≠ 0)
    (he : ∀ p, finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) v = (-Complex.I * (m p : ℂ)) • v) :
    ∃ S T : powersetCard ι j, ∀ p, m p =
      (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0) := by
  let b := b[j]
  have hne : ∃ a, b.repr v a ≠ 0 := by
    by_contra! h
    apply hv
    apply b.repr.injective
    apply Finsupp.ext
    intro a
    rw [LinearEquiv.map_zero, Finsupp.zero_apply]
    exact h a
  obtain ⟨⟨S,T⟩, hST⟩ := hne
  exact ⟨S, T, mixedExteriorTensor_weight_of_nonzero_coefficient j hV hρ hs m v he S T hST⟩

set_option backward.isDefEq.respectTransparency false in
/-- If the positive and negative supports each have the full exterior
degree, the simultaneous phase weight space is the line spanned by their
mixed exterior tensor.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_phaseWeight_mem_span (j : ℕ)
    (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j))
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p))
    (m : ι → ℤ) (S T : powersetCard ι j)
    (hS : ∀ p, p ∈ S.val ↔ m p = -1) (hT : ∀ p, p ∈ T.val ↔ m p = 1)
    (v : V[j]) (he : ∀ p, finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) v = (-Complex.I * (m p : ℂ)) • v) :
    v ∈ ℂ ∙ b[j] (S,T) := by
  let b := b[j]
  have hzero (U W : powersetCard ι j) (h : (U,W) ≠ (S,T)) : b.repr v (U,W) = 0 := by
    by_contra hn
    have hw := mixedExteriorTensor_weight_of_nonzero_coefficient j hV hρ hs m v he U W hn
    have hsu : S.val ⊆ U.val := by
      intro p hp
      have h' := hw p
      rw [(hS p).mp hp] at h'
      by_contra hnp
      rw [if_neg hnp, sub_zero] at h'
      split at h' <;> omega
    have htw : T.val ⊆ W.val := by
      intro p hp
      have h' := hw p
      rw [(hT p).mp hp] at h'
      by_contra hnp
      rw [if_neg hnp] at h'
      split at h' <;> omega
    have hUS : S = U := Subtype.ext (Finset.eq_of_subset_of_card_le hsu
      (by rw [powersetCard.card_eq S, powersetCard.card_eq U]))
    have hWT : T = W := Subtype.ext (Finset.eq_of_subset_of_card_le htw
      (by rw [powersetCard.card_eq T, powersetCard.card_eq W]))
    exact h (Prod.ext hUS.symm hWT.symm)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨b.repr v (S,T), ?_⟩
  apply b.repr.injective
  apply Finsupp.ext
  rintro ⟨U,W⟩
  rw [map_smul, Basis.repr_self, Finsupp.smul_apply]
  by_cases h : (U,W) = (S,T)
  · rw [h, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.single_eq_of_ne h, smul_zero, hzero U W h]

omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)] in
private theorem mixedExteriorTensor_positive_shift_excluded
    (k : ℕ) (m : ι → ℤ) (hm : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1)
    (hcard : (Finset.univ.filter fun i ↦ m i = 1).card = k)
    (i j : ι) (hij : i ≠ j) (horder : m j ≤ m i)
    (S T : powersetCard ι k) :
    ¬ ∀ p, m p + (Pi.single i (1 : ℤ) : ι → ℤ) p - (Pi.single j (1 : ℤ) : ι → ℤ) p =
      (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0) := by
  intro h
  have hbound (p : ι) : |(if p ∈ T.val then (1 : ℤ) else 0) -
      (if p ∈ S.val then 1 else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hi := hbound i
  have hj := hbound j
  rw [← h i] at hi
  rw [← h j] at hj
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm] at hi hj
  have hzi : m i = 0 := by
    have hmi := hm i
    have hmj := hm j
    rw [abs_le] at hi hj
    omega
  have hzj : m j = 0 := by
    have hmj := hm j
    rw [abs_le] at hj
    omega
  let P := Finset.univ.filter fun p ↦ m p = 1
  have hsub : insert i P ⊆ T.val := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have he := h p
      simp only [hzi, Pi.single_eq_same, Pi.single_eq_of_ne hij, zero_add, sub_zero] at he
      by_contra hn
      rw [if_neg hn] at he
      split at he <;> omega
    · have hp' : m p = 1 := (Finset.mem_filter.mp hp).2
      have hpi : p ≠ i := fun he ↦ by rw [he, hzi] at hp'; omega
      have hpj : p ≠ j := fun he ↦ by rw [he, hzj] at hp'; omega
      have he := h p
      simp only [hp', Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj, add_zero, sub_zero] at he
      by_contra hn
      rw [if_neg hn] at he
      split at he <;> omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [P, hzi]), show P.card = k from hcard,
    powersetCard.card_eq T] at hc
  omega

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- Every decreasing integral weight with exactly $k+1$ entries of each
sign and remaining entries zero is a highest weight of the mixed exterior
contraction kernel, with respect to the diagonal phase convention.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exists_typeC_mixedExterior_highestWeight_basis
    (k : ℕ) (hV : Module.Finite ℂ V[k+1])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) (k+1)))
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p))
    (d : Matrix ι ι ℂ →ₗ⁅ℂ⁆ Module.End ℂ V[k+1])
    (hd : ∀ i v, d (Matrix.single i i 1) v = Complex.I • finiteRepresentationDifferential
      hV _ hρ (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) v)
    (m : ι → ℤ) (hm : ∀ p, m p = -1 ∨ m p = 0 ∨ m p = 1) (hm' : Antitone m)
    (hp : (Finset.univ.filter fun p ↦ m p = 1).card = k+1)
    (hn : (Finset.univ.filter fun p ↦ m p = -1).card = k+1) :
    ∃ v : V[k+1], v ≠ 0 ∧ v ∈ (typeC_mixedExteriorTensorContraction k).ker ∧
      (∀ p, d (Matrix.single p p 1) v = (m p : ℂ) • v) ∧
      ∀ i j : ι, i < j → d (Matrix.single i j 1) v = 0 := by
  let S : powersetCard ι (k+1) := ⟨_, hn⟩
  let T : powersetCard ι (k+1) := ⟨_, hp⟩
  have hST : Disjoint S.val T.val := by
    rw [Finset.disjoint_left]
    intro p hp' hn'
    have ha : m p = -1 := (Finset.mem_filter.mp hp').2
    have hb : m p = 1 := (Finset.mem_filter.mp hn').2
    omega
  let v := b[k+1] (S,T)
  have hD (p : ι) : d (Matrix.single p p 1) v = (m p : ℂ) • v := by
    rw [hd, show finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) v = _ from
        typeC_mixedExteriorTensor_differential_phase_basis (k+1) hV hρ p (hs p) S T,
      smul_smul]
    have he : (if p ∈ T.val then (1 : ℤ) else 0) - (if p ∈ S.val then 1 else 0) = m p := by
      rcases hm p with h | h | h <;> simp [S, T, h]
    rw [he, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨v, Basis.ne_zero _ _, typeC_mixedExteriorTensor_basis_mem_contractionKer k S T hST,
    hD, ?_⟩
  let : LieRingModule (Matrix ι ι ℂ) V[k+1] := LieRingModule.compLieHom _ d
  let : LieModule ℂ (Matrix ι ι ℂ) V[k+1] := LieModule.compLieHom _ d
  intro i j hij
  by_contra hne
  let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
  have hvD (p : ι) : ⁅Matrix.single p p (1 : ℂ), v⁆ = (m p : ℂ) • v := hD p
  have hw (p : ι) : d (Matrix.single p p 1) (d (Matrix.single i j 1) v) =
      (w p : ℂ) • d (Matrix.single i j 1) v :=
    matrixSingle_lie_of_diagonalWeight m v hvD i j p
  have hw' (p : ι) : finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) (d (Matrix.single i j 1) v) =
        (-Complex.I * (w p : ℂ)) • d (Matrix.single i j 1) v := by
    have hh := hw p
    rw [hd] at hh
    have he := congrArg (fun u : V[k+1] ↦ -Complex.I • u) hh
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using he
  obtain ⟨U,V,hUV⟩ := mixedExteriorTensor_exists_basis_weight (k+1) hV hρ hs w _ hne hw'
  exact mixedExteriorTensor_positive_shift_excluded (k+1) m hm hp i j hij.ne (hm' hij.le)
    U V hUV

set_option backward.isDefEq.respectTransparency false in
/-- In positive exterior degree, the mixed contraction kernel contains
a highest-weight vector of each allowed dominant weight, and the
ambient phase space of that weight is its line.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exists_typeC_mixedExterior_highestWeight_line
    (k : ℕ) (hV : Module.Finite ℂ V[k+1])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) (k+1)))
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p))
    (d : Matrix ι ι ℂ →ₗ⁅ℂ⁆ Module.End ℂ V[k+1])
    (hd : ∀ i v, d (Matrix.single i i 1) v = Complex.I • finiteRepresentationDifferential
      hV _ hρ (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) v)
    (m : ι → ℤ) (hm : ∀ p, m p = -1 ∨ m p = 0 ∨ m p = 1) (hm' : Antitone m)
    (hp : (Finset.univ.filter fun p ↦ m p = 1).card = k+1)
    (hn : (Finset.univ.filter fun p ↦ m p = -1).card = k+1) :
    ∃ v : V[k+1], v ≠ 0 ∧ v ∈ (typeC_mixedExteriorTensorContraction k).ker ∧
      (∀ p, d (Matrix.single p p 1) v = (m p : ℂ) • v) ∧
      (∀ i j : ι, i < j → d (Matrix.single i j 1) v = 0) ∧
      ∀ u : V[k+1], (∀ p, d (Matrix.single p p 1) u = (m p : ℂ) • u) → u ∈ ℂ ∙ v := by
  obtain ⟨v, hv, hker, hD, hU⟩ :=
    exists_typeC_mixedExterior_highestWeight_basis k hV hρ hs d hd m hm hm' hp hn
  let S : powersetCard ι (k+1) := ⟨_, hn⟩
  let T : powersetCard ι (k+1) := ⟨_, hp⟩
  have hS (p : ι) : p ∈ S.val ↔ m p = -1 := by simp [S]
  have hT (p : ι) : p ∈ T.val ↔ m p = 1 := by simp [T]
  have hphase (x : V[k+1]) (hx : ∀ p, d (Matrix.single p p 1) x = (m p : ℂ) • x)
      (p : ι) : finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
        (typeCCompactCoordinatePhase_zero p)) x = (-Complex.I * (m p : ℂ)) • x := by
    have he := hx p
    rw [hd] at he
    have he' := congrArg (fun y : V[k+1] ↦ -Complex.I • y) he
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using he'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (typeC_mixedExteriorTensor_phaseWeight_mem_span (k+1) hV hρ hs m S T hS hT v (hphase v hD))
  have hc0 : c ≠ 0 := fun h ↦ hv (by simpa [h] using hc.symm)
  refine ⟨v, hv, hker, hD, hU, fun u hu ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (typeC_mixedExteriorTensor_phaseWeight_mem_span (k+1) hV hρ hs m S T hS hT u (hphase u hu))
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a / c, ?_⟩
  rw [← hc, smul_smul, div_mul_cancel₀ _ hc0, ha]

section CompactSummand

variable [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup ι)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A nonzero vector in a one-dimensional mixed exterior phase space is
contained in an irreducible compact subrepresentation of its compact span.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exists_typeC_irreducible_mixedExteriorSubmodule_of_phaseLine
    (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j))
    (m : ι → ℤ)
    (v : V[j]) (hv : v ≠ 0)
    (he : ∀ p, finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) v = (-Complex.I * (m p : ℂ)) • v)
    (hline : ∀ w : V[j], (∀ p, finiteRepresentationDifferential hV _ hρ
      (rootCompactGenerator (β p) (typeCCompactCoordinatePhase_zero p)) w =
        (-Complex.I * (m p : ℂ)) • w) → w ∈ ℂ ∙ v) :
    let ρ := symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j
    ∃ S : Submodule ℂ[↥KC] ρ.asModule, IsSimpleModule ℂ[↥KC] S ∧
      ρ.asModuleEquiv.symm v ∈ S ∧ S ≤ ℂ[↥KC] ∙ ρ.asModuleEquiv.symm v := by
  let ρ := symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j
  let x := ρ.asModuleEquiv.symm v
  let R := ℂ[↥KC]
  let L := R ∙ x
  let : IsSemisimpleModule R ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (isSemisimpleRepresentation_of_smoothFinite hV ρ hρ)
  have hL : L ≠ ⊥ := by
    intro h
    have hx : x ∈ L := Submodule.mem_span_singleton_self x
    rw [h, Submodule.mem_bot] at hx
    exact hv (ρ.asModuleEquiv.symm.injective (by simpa [x] using hx))
  obtain ⟨S, hS, hsimple⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le L).resolve_left hL
  let : IsSimpleModule R S := hsimple
  let : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨T,hT⟩ := exists_isCompl S
  let P : ρ.asModule →ₗ[R] ρ.asModule := S.subtype.comp (S.projectionOnto T hT)
  have hPx : P x ≠ 0 := by
    intro h
    have hk : L ≤ LinearMap.ker P := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
    obtain ⟨y,hy⟩ := exists_ne (0 : S)
    have hz := LinearMap.mem_ker.mp (hk (hS y.property))
    change P y.val = 0 at hz
    rw [show P y.val = y.val from congrArg Subtype.val (S.projectionOnto_apply_left hT y)] at hz
    exact hy (Subtype.ext hz)
  let p := (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).symm P
  let w := p v
  have hw : w ≠ 0 := by
    intro h
    apply hPx
    change ρ.asModuleEquiv (P x) = 0 at h
    exact ρ.asModuleEquiv.injective (h.trans (map_zero ρ.asModuleEquiv).symm)
  have hwphase (i : ι) : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i)
      (typeCCompactCoordinatePhase_zero i)) w = (-Complex.I * (m i : ℂ)) • w := by
    have hn := finiteRepresentationDifferential_natural_of_intertwining hV hV ρ ρ hρ hρ
      p.toLinearMap (p.isIntertwining ρ ρ)
      (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) v
    change p (finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (β i)
      (typeCCompactCoordinatePhase_zero i)) v) = _ at hn
    rw [he i, map_smul] at hn
    exact hn.symm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hline w hwphase)
  have hc0 : c ≠ 0 := fun h ↦ hw (by simpa [h] using hc.symm)
  have hmem : ρ.asModuleEquiv.symm w ∈ S := by
    change ρ.asModuleEquiv.symm (p v) ∈ S
    have h : ρ.asModuleEquiv.symm (p v) = P x := by
      change ρ.asModuleEquiv.symm (ρ.asModuleEquiv (P x)) = P x
      exact ρ.asModuleEquiv.symm_apply_apply _
    rw [h]
    exact (S.projectionOnto T hT x).property
  refine ⟨S, hsimple, ?_, hS⟩
  have hcw : c⁻¹ • w = v := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [← hcw, ρ.asModuleEquiv_symm_map_smul]
  exact S.smul_mem (algebraMap ℂ R c⁻¹) hmem

end CompactSummand

end Langlands.RealCoveringGroups
