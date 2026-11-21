import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorPowerContraction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel

/-! # The mixed exterior tensor of the compact symplectic group -/

noncomputable section

open Matrix Module Set
open scoped BigOperators TensorProduct Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "C" => symplecticOrthogonalComplexMatrix (ι := ι)
local notation "conj" => (starRingEnd ℂ)

local instance typeCMixedExteriorTensorComplexModule (j : ℕ) : Module ℂ V[j] :=
  TensorProduct.instModule
local instance typeCMixedExteriorTensorAddCommGroup (j : ℕ) : AddCommGroup V[j] :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "Q" => (typeCConjugateComplexMatrix (ι := ι))

/-- The product of the exterior powers of the defining and conjugate
defining actions of the compact symplectic group.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
def symplecticCompactMixedExteriorTensorRepresentation (j : ℕ) :
    Representation ℂ KC V[j] :=
  matrixExteriorTensorProductRepresentation C Q j

omit [LinearOrder ι] in
private theorem mixedCoordinatePairing_invariant (g : KC) (x y : ι → ℂ) :
    (C g).toLin' x ⬝ᵥ (Q g).toLin' y = x ⬝ᵥ y := by
  have hT : (C g)ᵀ = Q g⁻¹ := by
    rw [typeCConjugateComplexMatrix_inv]
    ext i j
    change C g j i = star (star (C g j i))
    rw [star_star]
  calc
    (C g).toLin' x ⬝ᵥ (Q g).toLin' y = x ⬝ᵥ ((C g)ᵀ *ᵥ ((Q g) *ᵥ y)) := by
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.dotProduct_transpose_mulVec]
      exact dotProduct_comm _ _
    _ = x ⬝ᵥ y := by
      rw [hT, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

/-- The contraction of the mixed exterior tensor is equivariant for the
compact symplectic action.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
def typeC_mixedExteriorTensorContraction (k : ℕ) :
    (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) (k+1)).IntertwiningMap
      (symplecticCompactMixedExteriorTensorRepresentation k) where
  toLinearMap := exteriorPowerContraction (dotProductBilin ℂ ℂ) k
  isIntertwining' := fun g ↦ by
    change (exteriorPowerContraction (dotProductBilin ℂ ℂ) k).comp
      (TensorProduct.map (exteriorPower.map (k+1) (C g).toLin')
        (exteriorPower.map (k+1) (Q g).toLin')) =
      (TensorProduct.map (exteriorPower.map k (C g).toLin')
        (exteriorPower.map k (Q g).toLin')).comp
          (exteriorPowerContraction (dotProductBilin ℂ ℂ) k)
    exact exteriorPowerContraction_comp_map _ k _ _ (mixedCoordinatePairing_invariant g)

private def removeExteriorSubset (k : ℕ) (S : powersetCard ι (k + 1)) (i : Fin (k + 1)) :
    powersetCard ι k :=
  powersetCard.ofFinEmbEquiv ((Fin.succAboveOrderEmb i).trans (powersetCard.ofFinEmbEquiv.symm S))

omit [Fintype ι] in
private theorem removeExteriorSubset_val (k : ℕ) (S : powersetCard ι (k + 1))
    (i : Fin (k + 1)) :
    (removeExteriorSubset k S i).val = S.val.erase (powersetCard.ofFinEmbEquiv.symm S i) := by
  let f := powersetCard.ofFinEmbEquiv.symm S
  ext j
  change j ∈ powersetCard.ofFinEmbEquiv ((Fin.succAboveOrderEmb i).trans f) ↔ j ∈ S.val.erase (f i)
  rw [powersetCard.mem_ofFinEmbEquiv_iff_mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun h ↦ Fin.succAbove_ne i l (f.injective h),
      (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨i.succAbove l, rfl⟩⟩
  · rintro ⟨hne, hS⟩
    obtain ⟨l, hl⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hS
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (show l ≠ i from fun h ↦ hne (hl.symm.trans (congrArg f h)))
    exact ⟨r, by change f (i.succAbove r) = j; rw [hr, hl]⟩

local notation "e[" j "]" => Basis.exteriorPower j (Pi.basisFun ℂ ι)

-- The two exterior signs agree on a diagonal tensor.
private theorem mixedExteriorTensorContraction_diagonal_basis (k : ℕ)
    (S : powersetCard ι (k + 1)) :
    typeC_mixedExteriorTensorContraction k (e[k+1] S ⊗ₜ[ℂ] e[k+1] S) =
      ∑ i : Fin (k + 1), e[k] (removeExteriorSubset k S i) ⊗ₜ[ℂ]
        e[k] (removeExteriorSubset k S i) := by
  let f := powersetCard.ofFinEmbEquiv.symm S
  let x (i : Fin (k + 1)) := Pi.basisFun ℂ ι (f i)
  have hS : e[k+1] S = exteriorPower.ιMulti ℂ (k+1) x :=
    exteriorPower.basis_apply ℂ (k + 1) (Pi.basisFun ℂ ι) S
  rw [hS]
  change exteriorPowerContraction (dotProductBilin ℂ ℂ) k
    (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k+1) x) = _
  rw [exteriorPowerContraction_ιMulti_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have hs : (-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]
      simp
    have he : exteriorPower.ιMulti ℂ k (i.removeNth x) =
        e[k] (removeExteriorSubset k S i) := by
      simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, removeExteriorSubset,
        Equiv.symm_apply_apply]
      rfl
    rw [hs, he]
    simp [x, dotProductBilin, Pi.basisFun_apply]
  · intro j _ hji
    have hne : f i ≠ f j := fun h ↦ hji (f.injective h).symm
    simp [x, dotProductBilin, Pi.basisFun_apply, hne]
  · simp

omit [Fintype ι] in
private theorem removeExteriorSubset_existsUnique (k : ℕ) (S : powersetCard ι (k + 1))
    (T : powersetCard ι k) (hT : T.val ⊆ S.val) :
    ∃! i, removeExteriorSubset k S i = T := by
  let f := powersetCard.ofFinEmbEquiv.symm S
  have hcard : (S.val \ T.val).card = 1 := by
    rw [Finset.card_sdiff_of_subset hT, powersetCard.card_eq S, powersetCard.card_eq T]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hx' : x ∈ S.val \ T.val := by rw [hx]; simp
  obtain ⟨i, hi⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr
    (Finset.mem_sdiff.mp hx').1
  refine ⟨i, ?_, ?_⟩
  · apply Subtype.ext
    rw [removeExteriorSubset_val, hi]
    ext y
    rw [Finset.mem_erase]
    constructor
    · rintro ⟨hne, hy⟩
      by_contra hyT
      exact hne (by simpa [hx] using (Finset.mem_sdiff.mpr ⟨hy, hyT⟩ : y ∈ S.val \ T.val))
    · intro hy
      exact ⟨fun h ↦ (Finset.mem_sdiff.mp hx').2 (h ▸ hy), hT hy⟩
  · intro j hj
    have hj' : f j ∈ S.val \ T.val := Finset.mem_sdiff.mpr
      ⟨(powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨j, rfl⟩, by
        rw [← hj, removeExteriorSubset_val]
        exact Finset.notMem_erase _ _⟩
    exact f.injective ((by simpa [hx] using hj' : f j = x).trans hi.symm)

/-- On diagonal basis tensors, the coordinate expression of mixed exterior
contraction is subset deletion.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exteriorTensorDiagonal_mixedExteriorTensorContraction_basis (k : ℕ)
    (S : powersetCard ι (k + 1)) :
    exteriorTensorDiagonal k (typeC_mixedExteriorTensorContraction k (e[k+1] S ⊗ₜ[ℂ] e[k+1] S)) =
      subsetDeletion k (Pi.single S 1) := by
  ext T
  rw [mixedExteriorTensorContraction_diagonal_basis, map_sum, Finset.sum_apply, subsetDeletion_single]
  have he (R : powersetCard ι k) :
      exteriorTensorDiagonal k (e[k] R ⊗ₜ[ℂ] e[k] R) T = if R = T then 1 else 0 := by
    rw [← Basis.tensorProduct_apply]
    simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, Prod.mk.injEq, and_self]
  simp_rw [he]
  by_cases hT : T.val ⊆ S.val
  · obtain ⟨i, hi, hu⟩ := removeExteriorSubset_existsUnique k S T hT
    rw [if_pos hT, Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      simp [show removeExteriorSubset k S j ≠ T from fun h ↦ hj (hu j h)]
    · simp
  · rw [if_neg hT]
    apply Finset.sum_eq_zero
    intro i _
    have hne : removeExteriorSubset k S i ≠ T := by
      intro h
      apply hT
      rw [← h, removeExteriorSubset_val]
      exact Finset.erase_subset _ _
    simp [hne]

set_option backward.isDefEq.respectTransparency false in
/-- On the Cartan-fixed mixed exterior tensors, contraction is subset
deletion in diagonal coordinates.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exteriorTensorDiagonal_mixedExteriorTensorContraction (k : ℕ) (v : V[k+1])
    (hv : v ∈ exteriorTensorDiagonalSubspace k.succ) :
    exteriorTensorDiagonal k (typeC_mixedExteriorTensorContraction k v) =
      subsetDeletion k (exteriorTensorDiagonal (k+1) v) := by
  let b := Basis.tensorProduct e[k+1] e[k+1]
  have hs (p : powersetCard ι (k+1) × powersetCard ι (k+1)) (hp : p.1 ≠ p.2) :
      b.repr v p = 0 := by
    have hh := (Submodule.mem_iInf _).mp hv ⟨p, hp⟩
    exact LinearMap.mem_ker.mp hh
  have hsum : (∑ p, b.repr v p • b p) = v := b.sum_repr v
  let F := (exteriorTensorDiagonal (ι := ι) k).comp
    (typeC_mixedExteriorTensorContraction k).toLinearMap
  let G := (subsetDeletion (ι := ι) k).comp (exteriorTensorDiagonal (k+1))
  change F v = G v
  rw [← hsum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨S,T⟩ _
  by_cases h : S = T
  · subst T
    rw [map_smul, map_smul]
    congr 1
    have he : exteriorTensorDiagonal (k+1) (b (S,S)) = Pi.single S 1 := by
      ext R
      simp only [b, exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, Prod.mk.injEq, and_self, Pi.single_apply]
      by_cases hR : S = R
      · subst R
        rfl
      · simp only [if_neg hR, if_neg (Ne.symm hR)]
    change exteriorTensorDiagonal k (typeC_mixedExteriorTensorContraction k (b (S,S))) =
      subsetDeletion k (exteriorTensorDiagonal (k+1) (b (S,S)))
    rw [he]
    simpa only [b, Basis.tensorProduct_apply'] using
      exteriorTensorDiagonal_mixedExteriorTensorContraction_basis k S
  · rw [hs (S,T) h, zero_smul, map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- For a diagonal mixed tensor, vanishing of its contraction is equivalent
to vanishing of the deletion of its diagonal coefficients.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensorContraction_eq_zero_iff (k : ℕ) (v : V[k+1])
    (hv : v ∈ exteriorTensorDiagonalSubspace k.succ) :
    typeC_mixedExteriorTensorContraction k v = 0 ↔
      subsetDeletion k (exteriorTensorDiagonal (k+1) v) = 0 := by
  let b := Basis.tensorProduct e[k+1] e[k+1]
  let T := (typeC_mixedExteriorTensorContraction (ι := ι) k).toLinearMap
  have hs (p : powersetCard ι (k+1) × powersetCard ι (k+1)) (hp : p.1 ≠ p.2) :
      b.repr v p = 0 :=
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv ⟨p, hp⟩)
  have hd (S : powersetCard ι k) : e[k] S ⊗ₜ[ℂ] e[k] S ∈ exteriorTensorDiagonalSubspace k := by
    apply (Submodule.mem_iInf _).mpr
    rintro ⟨⟨R,P⟩, hne⟩
    apply LinearMap.mem_ker.mpr
    rw [← Basis.tensorProduct_apply]
    change (e[k].tensorProduct e[k]).repr ((e[k].tensorProduct e[k]) (S,S)) (R,P) = 0
    have hp : (R,P) ≠ (S,S) := fun h ↦ hne ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    rw [Basis.repr_self, Finsupp.single_eq_of_ne hp]
  have hTv : T v ∈ exteriorTensorDiagonalSubspace k := by
    rw [← b.sum_repr v, map_sum]
    apply Submodule.sum_mem
    rintro ⟨S,U⟩ _
    by_cases h : S = U
    · subst U
      rw [map_smul]
      apply Submodule.smul_mem
      change typeC_mixedExteriorTensorContraction k (b (S,S)) ∈ exteriorTensorDiagonalSubspace k
      rw [show b (S,S) = e[k+1] S ⊗ₜ[ℂ] e[k+1] S from Basis.tensorProduct_apply' _ _ _,
        mixedExteriorTensorContraction_diagonal_basis]
      exact Submodule.sum_mem _ (fun i _ ↦ hd (removeExteriorSubset k S i))
    · rw [hs (S,U) h, zero_smul, map_zero]
      exact Submodule.zero_mem _
  rw [← exteriorTensorDiagonal_mixedExteriorTensorContraction k v hv]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    let f := exteriorTensorDiagonalFixedEquiv (ι := ι) k
    have he : f ⟨T v, hTv⟩ = f 0 := h.trans (map_zero f).symm
    exact congrArg Subtype.val (f.injective he)

omit [LinearOrder ι] in
private theorem toLin'_conjugate_apply (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A.map conj).toLin' (fun i ↦ conj (v i)) = fun i ↦ conj (A.toLin' v i) := by
  funext i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private def conjugateCoordinateBasis (b : Basis ι ℂ (ι → ℂ)) : Basis ι ℂ (ι → ℂ) :=
  let E := b.equivFun.symm
  let A := LinearMap.toMatrix' E.toLinearMap
  let hA : IsUnit A := (Module.End.isUnit_iff E.toLinearMap).mpr E.bijective |>.map
    (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).symm.toMonoidHom
  let L := (A.map conj).toLin'
  let hL : Function.Bijective L :=
    (Module.End.isUnit_iff L).mp ((hA.map (starRingEnd ℂ).mapMatrix).map
      (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).toMonoidHom)
  (Pi.basisFun ℂ ι).map (LinearEquiv.ofBijective L hL)

omit [LinearOrder ι] in
set_option backward.isDefEq.respectTransparency false in
private theorem conjugateCoordinateBasis_apply (b : Basis ι ℂ (ι → ℂ)) (i : ι) :
    conjugateCoordinateBasis b i = fun a ↦ conj (b i a) := by
  let A := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  change (A.map conj).toLin' (Pi.basisFun ℂ ι i) = _
  have hpi : (fun a ↦ conj (Pi.basisFun ℂ ι i a)) = Pi.basisFun ℂ ι i := by
    funext a
    by_cases h : a = i <;> simp [Pi.basisFun_apply, h]
  have hA : A.toLin' = b.equivFun.symm.toLinearMap := Matrix.toLin'_toMatrix' _
  have hi : A.toLin' (Pi.basisFun ℂ ι i) = b i := by
    rw [hA]
    apply b.equivFun.injective
    simp [Basis.equivFun_apply]
  calc
    _ = (A.map conj).toLin' (fun a ↦ conj (Pi.basisFun ℂ ι i a)) := congrArg _ hpi.symm
    _ = _ := by rw [toLin'_conjugate_apply, hi]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Entrywise conjugation negates the rotation weights of an exterior power. -/
theorem conjugateRotation_exteriorWeights (j : ℕ) (γ : ℝ → KC)
    (h : ∃ (b : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (C (γ t)).toLin' (b i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i) ∧
      ∀ S : powersetCard ι j,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1) :
    ∃ (b : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (Q (γ t)).toLin' (b i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i) ∧
      ∀ S : powersetCard ι j,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1 := by
  obtain ⟨b, m, hb, hm⟩ := h
  refine ⟨conjugateCoordinateBasis b, -m, ?_, ?_⟩
  · intro t i
    rw [conjugateCoordinateBasis_apply]
    change ((C (γ t)).map conj).toLin' (fun a ↦ conj (b i a)) = _
    rw [toLin'_conjugate_apply, hb t i]
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal, map_intCast, Pi.neg_apply, Int.cast_neg]
    simp only [mul_neg, neg_mul]
  · intro S
    have hS := hm S
    dsimp only at hS ⊢
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact ⟨by linarith [hS.2], by linarith [hS.1]⟩

section Smooth

variable {κ E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]

local instance typeCMixedExteriorTensorRealModule (j : ℕ) : Module ℝ V[j] :=
  Module.restrictScalars ℝ ℂ V[j]
local instance typeCMixedExteriorTensorScalarTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] :=
  IsScalarTower.restrictScalars ℝ ℂ V[j]

set_option backward.isDefEq.respectTransparency false in
/-- Smooth real matrix entries give a smooth mixed exterior action.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem isSmoothFiniteRepresentation_typeC_mixedExteriorTensor
    (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hEntry : ∀ i l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i l)) :
    IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j) := by
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  have hr (i l : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : KC ↦ C g i l) := by
    simp_rw [symplecticOrthogonalComplexMatrix_entry]
    exact (Complex.ofRealCLM.contMDiff.comp (hEntry (.inl i) (.inl l))).add
      (contMDiff_const.mul (Complex.ofRealCLM.contMDiff.comp (hEntry (.inr i) (.inl l))))
  have hr' (i l : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun g : KC ↦ Q g i l) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (hr i l)
  exact isSmoothFiniteRepresentation_matrixExteriorTensorProduct C Q j hV hr hr'


set_option backward.isDefEq.respectTransparency false in
/-- Smooth matrix entries and the exterior weight bound for the defining
action imply smoothness and level at most two for the mixed exterior tensor.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exists_smooth_level_two_symplecticCompactMixedExteriorTensor
    (j : ℕ) (hV : Module.Finite ℂ V[j])
    (hEntry : ∀ i l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i l))
    (γ : κ → ℝ → KC) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hweight : ∀ a, ∃ (b : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (C (γ a t)).toLin' (b i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i) ∧
      ∀ S : powersetCard ι j,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1) :
    ∃ h : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j),
      HasRepresentationLevelAtMost hV _ h
        (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a)) 2 := by
  let h := isSmoothFiniteRepresentation_typeC_mixedExteriorTensor j hV hEntry
  exact ⟨h, hasRepresentationLevelAtMost_matrixExteriorTensorProduct_of_weights C
    Q j hV h γ hs h0 hweight
    (fun a ↦ conjugateRotation_exteriorWeights j (γ a) (hweight a))⟩

end Smooth


section Fixed

local notation "A" => symplecticDiagonalMatrixSubgroup ι
set_option quotPrecheck false in
local notation "N" => (show Subgroup (Matrix.symplecticGroup ι ℝ) from
  symplecticOrthogonalSubgroup ι ⊓ Subgroup.normalizer
    (symplecticDiagonalMatrixSubgroup ι : Set (Matrix.symplecticGroup ι ℝ)))
set_option quotPrecheck false in
local notation "D" => (symplecticDiagonalMatrixSubgroup ι).subgroupOf N
set_option quotPrecheck false in
local notation "q" => SemidirectProduct.rightHom.comp (typeCCompactWeylEquiv (ι := ι)).toMonoidHom
local notation "r[" k "]" => symplecticCompactMixedExteriorTensorRepresentation (ι := ι) k
set_option quotPrecheck false in
local notation "b[" k "]" => Basis.tensorProduct e[k] e[k]

private theorem complex_phase_mul_conj_eq_one {d : ℂ}
    (h : d * d = 1 ∨ d * d = -1) : d * conj d = 1 := by
  rcases h with h | h
  · rcases mul_self_eq_one_iff.mp h with rfl | rfl <;> norm_num
  · have h' : (d * Complex.I) * (d * Complex.I) = 1 := by
      rw [mul_mul_mul_comm, h, Complex.I_mul_I, neg_mul_neg, one_mul]
    rcases mul_self_eq_one_iff.mp h' with he | he
    · have hd : d = -Complex.I := by
        calc
          d = (d * Complex.I) * (-Complex.I) := by rw [mul_assoc, mul_neg, Complex.I_mul_I]; simp
          _ = -Complex.I := by rw [he, one_mul]
      rw [hd, Complex.conj_neg_I, neg_mul, Complex.I_mul_I, neg_neg]
    · have hd : d = Complex.I := by
        calc
          d = (d * Complex.I) * (-Complex.I) := by rw [mul_assoc, mul_neg, Complex.I_mul_I]; simp
          _ = Complex.I := by rw [he]; simp
      rw [hd, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem mixedExteriorTensor_diagonal_intertwines
    (k : ℕ) (σ : Equiv.Perm ι) (d : ι → ℂ) (B : Matrix ι ι ℂ)
    (hB : ∀ i j, B i j = if i = σ j then d j else 0)
    (hd : ∀ i, d i * conj (d i) = 1) :
    (exteriorTensorDiagonal k).comp (TensorProduct.map (exteriorPower.map k B.toLin')
      (exteriorPower.map k (B.map conj).toLin')) =
      (unsignedSubsetRepresentation k σ).comp (exteriorTensorDiagonal k) := by
  have hcol (j : ι) : B.toLin' (Pi.basisFun ℂ ι j) =
      d j • Pi.basisFun ℂ ι (σ j) := by
    funext i
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, hB]
    by_cases hij : i = σ j <;> simp [hij, Pi.basisFun_apply]
  have hcol' (j : ι) : (B.map conj).toLin' (Pi.basisFun ℂ ι j) =
      conj (d j) • Pi.basisFun ℂ ι (σ j) := by
    funext i
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.map_apply, hB]
    by_cases hij : i = σ j <;> simp [hij, Pi.basisFun_apply]
  let P := subsetPermutation k σ
  let c (S : powersetCard ι k) := ∏ i ∈ S.val, d i
  let c' (S : powersetCard ι k) := ∏ i ∈ S.val, conj (d i)
  have hcc (S : powersetCard ι k) : c S * c' S = 1 := by
    simp only [c, c', ← Finset.prod_mul_distrib, hd, Finset.prod_const_one]
  have hb (S T : powersetCard ι k) :
      ∃ u : ℂ, (S = T → u = 1) ∧
        TensorProduct.map (exteriorPower.map k B.toLin') (exteriorPower.map k (B.map conj).toLin')
          (b[k] (S, T)) = u • b[k] (P S, P T) := by
    obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis_commonSign k σ S
    obtain ⟨η, hη⟩ := exteriorPower_monomial_basis_commonSign k σ T
    by_cases h : S = T
    · subst T
      have he := hε d B.toLin' hcol
      have hf := hε (fun i ↦ conj (d i)) (B.map conj).toLin' hcol'
      have hs : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or ε with h | h <;> norm_num [h]
      have hu : (c S * ((ε : ℤ) : ℂ)) * (c' S * ((ε : ℤ) : ℂ)) = 1 := by
        rw [mul_mul_mul_comm, hcc, hs, one_mul]
      exact ⟨1, fun _ ↦ rfl, by
        simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, he, hf,
          TensorProduct.smul_tmul_smul]
        change ((c S * ((ε : ℤ) : ℂ)) * (c' S * ((ε : ℤ) : ℂ))) •
          (e[k] (P S) ⊗ₜ[ℂ] e[k] (P S)) = (1 : ℂ) • _
        rw [hu]⟩
    · exact ⟨(c S * ((ε : ℤ) : ℂ)) * (c' T * ((η : ℤ) : ℂ)),
        fun h' ↦ (h h').elim, by
          simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, hε d B.toLin' hcol,
            hη (fun i ↦ conj (d i)) (B.map conj).toLin' hcol', TensorProduct.smul_tmul_smul]
          rfl⟩
  apply (b[k]).ext
  rintro ⟨S, T⟩
  funext R
  change exteriorTensorDiagonal k (TensorProduct.map (exteriorPower.map k B.toLin')
      (exteriorPower.map k (B.map conj).toLin') (b[k] (S, T))) R =
    exteriorTensorDiagonal k (b[k] (S, T)) (P.symm R)
  obtain ⟨u, hu, hu'⟩ := hb S T
  rw [hu', map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply]
  have hp : (P S, P T) = (R, R) ↔ (S, T) = (P.symm R, P.symm R) := by
    simp only [Prod.mk.injEq, Equiv.eq_symm_apply]
  by_cases h : (P S, P T) = (R, R)
  · have hST : S = T := P.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    rw [if_pos h, if_pos (hp.mp h), hu hST, one_mul]
  · rw [if_neg h, if_neg (mt hp.mpr h), mul_zero]

omit [LinearOrder ι] in
private theorem mixedExteriorTensor_eq_square_on_diagonal (k : ℕ) (g : KC)
    (hg : g.val.val.IsDiag) :
    r[k] g = symplecticCompactExteriorTensorRepresentation k g := by
  have hd : C g ∈ Set.range (fun d : ι → ℤˣ ↦ diagonal (fun i ↦ ((d i : ℤ) : ℂ))) := by
    rw [← symplecticOrthogonalComplexMatrix_diagonal_range]
    exact ⟨g, hg, rfl⟩
  obtain ⟨d, h⟩ := hd
  have hC : Q g = C g := by
    change (C g).map conj = C g
    rw [← h]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  change TensorProduct.map (exteriorPower.map k (C g).toLin')
      (exteriorPower.map k (Q g).toLin') = _
  rw [hC]
  rfl

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Weyl action on the Cartan-fixed mixed exterior tensors is the
subset permutation action inflated along the quotient onto permutations.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
def typeCCompactMixedExteriorTensorFixedEquiv (k : ℕ) :
    Representation.Equiv
      (Representation.quotientToInvariants (compactNormalizerTypeRestriction A KC r[k]) D)
      ((unsignedSubsetRepresentation (ι := ι) k).comp q) := by
  let U := exteriorTensorDiagonalSubspace (ι := ι) k
  let J := Representation.invariants (k := ℂ) (V := V[k])
    ((compactNormalizerTypeRestriction A KC r[k]).comp (D).subtype)
  let inc : N →* KC := Subgroup.inclusion inf_le_left
  have hfixed (x : V[k]) : x ∈ J ↔ x ∈ U := by
    rw [← symplecticCompactExteriorTensor_fixed_diagonal_iff]
    constructor
    · intro h g hg
      let n : N := ⟨g.val, g.property, (A).le_normalizer hg⟩
      let m : D := ⟨n, hg⟩
      have hm : r[k] g x = x := h m
      rwa [mixedExteriorTensor_eq_square_on_diagonal k g hg] at hm
    · intro h m
      change r[k] (inc m.val) x = x
      have hm : (inc m.val).val.val.IsDiag := m.property
      rw [mixedExteriorTensor_eq_square_on_diagonal k (inc m.val) hm]
      exact h (inc m.val) hm
  let e : J ≃ₗ[ℂ] U :=
    { toFun := fun x ↦ ⟨x.val, (hfixed x.val).mp x.property⟩
      invFun := fun x ↦ ⟨x.val, (hfixed x.val).mpr x.property⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  refine Representation.Equiv.mk (e.trans (exteriorTensorDiagonalFixedEquiv k)) ?_
  intro w
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  apply LinearMap.ext
  intro x
  let s := typeCCompactNormalizerSignedPermutation g
  let B := C (inc g)
  change exteriorTensorDiagonal k (TensorProduct.map (exteriorPower.map k B.toLin')
      (exteriorPower.map k (B.map conj).toLin') x.val) =
    unsignedSubsetRepresentation k (typeCCompactWeylEquiv (QuotientGroup.mk g)).right
      (exteriorTensorDiagonal k x.val)
  rw [typeCCompactWeylEquiv_mk]
  obtain ⟨d, hd, hB⟩ := typeCCompactNormalizerSignedPermutation_entries g
  have hd' (i : ι) : d i * conj (d i) = 1 := by
    apply complex_phase_mul_conj_eq_one
    have hi : d i * d i = ((s.left (s.right i) : ℤ) : ℂ) := hd i
    rcases Int.units_eq_one_or (s.left (s.right i)) with h | h
    · rw [h] at hi
      exact Or.inl (by simpa using hi)
    · rw [h] at hi
      exact Or.inr (by simpa using hi)
  exact LinearMap.congr_fun (mixedExteriorTensor_diagonal_intertwines k s.right d B hB hd') x.val

private theorem mixedExteriorTensorFixedEquiv_apply (k : ℕ)
    (x : Representation.invariants ((compactNormalizerTypeRestriction A KC r[k]).comp (D).subtype)) :
    typeCCompactMixedExteriorTensorFixedEquiv (ι := ι) k x = exteriorTensorDiagonal k x.val := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The compact Cartan-fixed representation of the mixed contraction
kernel identifies with the inflated subset deletion kernel.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
def typeCCompactMixedContractionKernelFixedEquiv (k : ℕ) :
    Representation.Equiv
      (Representation.quotientToInvariants
        (compactNormalizerTypeRestriction A KC
          (typeC_mixedExteriorTensorContraction (ι := ι) k).ker.toRepresentation) D)
      ((twoRowDeletionKernel (ι := ι) k).toRepresentation.comp q) := by
  let T := typeC_mixedExteriorTensorContraction (ι := ι) k
  let r := T.ker.toRepresentation
  let U := Representation.invariants ((compactNormalizerTypeRestriction A KC r).comp (D).subtype)
  let J := Representation.invariants ((compactNormalizerTypeRestriction A KC r[k+1]).comp (D).subtype)
  let E := typeCCompactMixedExteriorTensorFixedEquiv (ι := ι) (k+1)
  let B := twoRowDeletionKernel (ι := ι) k
  have hx (x : U) : (x.val.val : V[k+1]) ∈ J := by
    intro m
    exact congrArg Subtype.val (x.property m)
  let inc : U →ₗ[ℂ] J :=
    { toFun := fun x ↦ ⟨x.val.val, hx x⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hdiag (x : J) : x.val ∈ exteriorTensorDiagonalSubspace (k+1) := by
    rw [← symplecticCompactExteriorTensor_fixed_diagonal_iff]
    intro g hg
    let n : N := ⟨g.val, g.property, (A).le_normalizer hg⟩
    let m : D := ⟨n, hg⟩
    have hm : r[k+1] g x.val = x.val := x.property m
    rwa [mixedExteriorTensor_eq_square_on_diagonal (k+1) g hg] at hm
  have hker (x : J) : E x ∈ B ↔ T x.val = 0 := by
    change subsetDeletion k (E x) = 0 ↔ _
    rw [mixedExteriorTensorFixedEquiv_apply]
    exact (typeC_mixedExteriorTensorContraction_eq_zero_iff k x.val (hdiag x)).symm
  let f : U →ₗ[ℂ] B.toSubmodule := (E.toLinearEquiv.toLinearMap.comp inc).codRestrict B.toSubmodule
    (fun x ↦ (hker (inc x)).mpr x.val.property)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun y : B.toSubmodule ↦ y.val) h
    change E (inc x) = E (inc y) at he
    have hi' : inc x = inc y := E.injective he
    exact congrArg (fun z : J ↦ z.val) hi'
  have hs : Function.Surjective f := by
    intro y
    let x : J := E.symm y.val
    have he : E x = y.val := E.apply_symm_apply _
    have ht : T x.val = 0 := (hker x).mp (he.symm ▸ y.property)
    let z : T.ker := ⟨x.val, ht⟩
    have hz : z ∈ U := fun m ↦ Subtype.ext (x.property m)
    refine ⟨⟨z, hz⟩, ?_⟩
    exact Subtype.ext he
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f ⟨hi, hs⟩) ?_
  intro w
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact E.toIntertwiningMap.isIntertwining _ _ (QuotientGroup.mk g) (inc x)

end Fixed

end Langlands.RealCoveringGroups
