import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit

/-! # The diagonal image of an isotropic compact exterior tensor orbit

Home node: `unitary_shimura.exterior_tensor_orbit_deletion`.
-/

noncomputable section

open Module Set Matrix
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "K" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "D" => (determinantOneDiagonalSigns ι : Type _)

omit [DecidableEq ι] [LinearOrder ι] in
private theorem sum_cofactor_products_eq_zero {k : ℕ}
    (v : Fin (k + 1) → ι → ℂ) (e : Fin k → ι)
    (hv : ∀ a b, v a ⬝ᵥ v b = 0) :
    ∑ i : ι, ((Matrix.of fun a j ↦ v a (Fin.cons (α := fun _ ↦ ι) i e j)).det)^2 = 0 := by
  let A (i : ι) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun a j ↦ v a (Fin.cons (α := fun _ ↦ ι) i e j)
  let c (a : Fin (k + 1)) : ℂ :=
    (-1) ^ (a : ℕ) * (Matrix.of fun (l m : Fin k) ↦ v (a.succAbove l) (e m)).det
  have hA (i : ι) : (A i).det = ∑ a, c a * v a i := by
    rw [Matrix.det_succ_column_zero]
    apply Finset.sum_congr rfl
    intro a _
    have hm : (A i).submatrix a.succAbove Fin.succ =
        (Matrix.of fun (l m : Fin k) ↦ v (a.succAbove l) (e m)) := by
      ext l m
      rfl
    rw [hm]
    change (-1) ^ (a : ℕ) * v a i * _ = _
    dsimp only [c]
    ring
  change ∑ i : ι, (A i).det ^ 2 = 0
  simp_rw [hA, pow_two, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  calc
    _ = ∑ i : ι, (c a * c b) * (v a i * v b i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (c a * c b) * (v a ⬝ᵥ v b) := by rw [dotProduct, Finset.mul_sum]
    _ = 0 := by rw [hv, mul_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem cofactor_sq_eq_diagonal {k : ℕ}
    (v : Fin (k + 1) → ι → ℂ) (T : powersetCard ι k)
    (i : {i // i ∉ T.val}) :
    ((Matrix.of fun a j ↦ v a (Fin.cons (α := fun _ ↦ ι) i.val (powersetCard.ofFinEmbEquiv.symm T) j)).det)^2 =
      exteriorTensorDiagonal (k + 1)
        (exteriorPower.ιMulti ℂ (k + 1) v ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k + 1) v)
        (insertSubset T i) := by
  let S := insertSubset T i
  let e := powersetCard.ofFinEmbEquiv.symm T
  let u := Fin.cons (α := fun _ ↦ ι) i.val (e : Fin k → ι)
  have hm (x : ι) : (∃ j, u j = x) ↔ x ∈ S.val := by
    change (∃ j, u j = x) ↔ x ∈ insert i.val T.val
    rw [Finset.mem_insert]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ (fun j ↦ ?_) j hj
      · exact fun h ↦ Or.inl h.symm
      · exact fun h ↦ Or.inr ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x).mp ⟨j, h⟩)
    · rintro (rfl | hx)
      · exact ⟨0, rfl⟩
      · obtain ⟨j, hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x).mpr hx
        exact ⟨j.succ, hj⟩
  have hi : Function.Injective u := by
    have hne (j : Fin k) : e j ≠ i.val := fun h ↦ i.property
      ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T i.val).mp ⟨j, h⟩)
    intro a b
    refine Fin.cases ?_ (fun a ↦ ?_) a <;> refine Fin.cases ?_ (fun b ↦ ?_) b
    · exact fun _ ↦ rfl
    · exact fun h ↦ (hne b h.symm).elim
    · exact fun h ↦ (hne a h).elim
    · exact fun h ↦ congrArg Fin.succ (e.injective h)
  let f : Fin (k + 1) ≃ S.val := Equiv.ofBijective
    (fun j ↦ ⟨u j, (hm _).mp ⟨j, rfl⟩⟩) (by
      constructor
      · intro j l h
        exact hi (congrArg Subtype.val h)
      · intro x
        obtain ⟨j, hj⟩ := (hm x.val).mpr x.property
        exact ⟨j, Subtype.ext hj⟩)
  let r := powersetCard.orderIsoOfFin S
  let σ : Equiv.Perm (Fin (k + 1)) := f.trans r.toEquiv.symm
  have hσ (j : Fin (k + 1)) : powersetCard.ofFinEmbEquiv.symm S (σ j) = u j := by
    change ((r.toEquiv (r.toEquiv.symm (f j))) : ι) = _
    rw [Equiv.apply_symm_apply]
    rfl
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun a j ↦ v a (powersetCard.ofFinEmbEquiv.symm S j)
  change (Matrix.of fun a j ↦ v a (u j)).det ^ 2 = _
  have hB : (Matrix.of fun a j ↦ v a (u j)) = B.submatrix id σ := by
    ext a j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, B, hσ]
  rw [hB, Matrix.det_permute']
  change (((Equiv.Perm.sign σ : ℤ) : ℂ) * B.det)^2 = _
  have hsign : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  rw [mul_pow, hsign, one_mul]
  let w := exteriorPower.ιMulti ℂ (k + 1) v
  change B.det ^ 2 = exteriorTensorDiagonal (k + 1) (w ⊗ₜ[ℂ] w) S
  simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
    Basis.tensorProduct_repr_tmul_apply, exteriorPower.basis_repr_apply,
    w, exteriorPower.ιMultiDual_apply_ιMulti, Basis.coord_apply, Pi.basisFun_repr, B, pow_two, smul_eq_mul]

/-- The diagonal of the tensor square of a wedge of pairwise isotropic
vectors lies in the two-row deletion kernel.

Blueprint: unitary_shimura.exterior_tensor_orbit_deletion
-/
theorem subsetDeletion_exteriorTensorDiagonal_eq_zero_of_isotropic {k : ℕ}
    (v : Fin (k + 1) → ι → ℂ) (hv : ∀ a b, v a ⬝ᵥ v b = 0) :
    let w := exteriorPower.ιMulti ℂ (k + 1) v
    subsetDeletion k (exteriorTensorDiagonal (k + 1) (w ⊗ₜ[ℂ] w)) = 0 := by
  intro w
  funext T
  rw [subsetDeletion_eq_sum_insert]
  let e := powersetCard.ofFinEmbEquiv.symm T
  let A (i : ι) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun a j ↦ v a (Fin.cons (α := fun _ ↦ ι) i (e : Fin k → ι) j)
  have hrep (i : ι) (hi : i ∈ T.val) : (A i).det = 0 := by
    obtain ⟨j, hj⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T i).mpr hi
    apply Matrix.det_zero_of_column_eq (Ne.symm (Fin.succ_ne_zero j))
    intro a
    change v a i = v a (e j)
    rw [hj]
  have hsum : ∑ i : ι, (A i).det ^ 2 = 0 :=
    sum_cofactor_products_eq_zero v e hv
  change (∑ i : {i // i ∉ T.val}, exteriorTensorDiagonal (k + 1) (w ⊗ₜ[ℂ] w)
    (insertSubset T i)) = 0
  calc
    _ = ∑ i : {i // i ∉ T.val}, (A i.val).det ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (cofactor_sq_eq_diagonal v T i).symm
    _ = ∑ i : ι, (A i).det ^ 2 := by
      have hfilter := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset ι))
        (fun i ↦ (A i).det ^ 2) (p := fun i ↦ i ∉ T.val)
      rw [Finset.subtype_univ] at hfilter
      rw [hfilter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T.val <;> simp [hi, hrep]
    _ = 0 := hsum


omit [LinearOrder ι] in
/-- A real special orthogonal matrix preserves the complex bilinear dot product.

Blueprint: unitary_shimura.exterior_tensor_orbit_deletion
-/
theorem specialOrthogonal_preserves_complex_dotProduct (g : K) (v w : ι → ℂ) :
    let A := (g.val.map (algebraMap ℝ ℂ)).toLin'
    (A v) ⬝ᵥ (A w) = v ⬝ᵥ w := by
  let C : Matrix ι ι ℝ →+* Matrix ι ι ℂ := (algebraMap ℝ ℂ).mapMatrix
  let B := C g.val
  have hg : g.valᵀ * g.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  have hB : Bᵀ * B = 1 := by
    change C g.valᵀ * C g.val = 1
    rw [← map_mul, hg, map_one]
  change (B.toLin' v) ⬝ᵥ (B.toLin' w) = _
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose B v, Matrix.vecMul_vecMul, hB, Matrix.vecMul_one]

omit [LinearOrder ι] in
/-- The vectors from disjoint coordinate pairs with imaginary coefficients
are pairwise isotropic.

Blueprint: unitary_shimura.exterior_tensor_orbit_deletion
-/
theorem coordinatePairFactors_isotropic {j : ℕ}
    (p : Fin j × Bool ↪ ι) (c : Fin j → ℂ) (hc : ∀ a, c a * c a = -1)
    (a b : Fin j) :
    (Pi.basisFun ℂ ι (p (a, false)) + c a • Pi.basisFun ℂ ι (p (a, true))) ⬝ᵥ
      (Pi.basisFun ℂ ι (p (b, false)) + c b • Pi.basisFun ℂ ι (p (b, true))) = 0 := by
  have hδ (i l : ι) :
      (Pi.basisFun ℂ ι i) ⬝ᵥ (Pi.basisFun ℂ ι l) = if i = l then 1 else 0 := by
    rw [Pi.basisFun_apply, Pi.basisFun_apply, single_one_dotProduct, Pi.single_apply]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hδ,
    p.injective.eq_iff, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, ite_false, zero_add, smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp [hc]
  · simp [h]

/-- The diagonal image of an isotropic exterior tensor orbit span is
contained in the two-row deletion kernel.

Blueprint: unitary_shimura.exterior_tensor_orbit_deletion
-/
theorem compactExteriorTensorOrbitSpan_le_comap_subsetDeletion
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) :
    let w := coordinatePairWedge p c
    (compactExteriorTensorOrbitSpan (k + 1) (w ⊗ₜ[ℂ] w)).toSubmodule ≤
      Submodule.comap (exteriorTensorDiagonal (k + 1)) (LinearMap.ker (subsetDeletion (ι := ι) k)) := by
  intro w
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  change subsetDeletion k (exteriorTensorDiagonal (k + 1)
    (compactExteriorTensorRepresentation (k + 1) g (w ⊗ₜ[ℂ] w))) = 0
  let A := (g.val.map (algebraMap ℝ ℂ)).toLin'
  let v (a : Fin (k + 1)) :=
    Pi.basisFun ℂ ι (p (a, false)) + c a • Pi.basisFun ℂ ι (p (a, true))
  have hw : compactExteriorPowerRepresentation (k + 1) g w =
      exteriorPower.ιMulti ℂ (k + 1) (fun a ↦ A (v a)) := by
    change exteriorPower.map (k + 1) A (exteriorPower.ιMulti ℂ (k + 1) v) = _
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  rw [compactExteriorTensorRepresentation, Representation.tprod_apply,
    TensorProduct.map_tmul, hw]
  exact subsetDeletion_exteriorTensorDiagonal_eq_zero_of_isotropic _ fun a b ↦ by
    rw [specialOrthogonal_preserves_complex_dotProduct]
    exact coordinatePairFactors_isotropic p c hc a b

/-- The diagonal image of the sign-fixed subspace of an isotropic exterior
tensor orbit span is exactly the two-row deletion kernel.

Blueprint: unitary_shimura.exterior_tensor_orbit_deletion
-/
theorem diagonal_compactExteriorTensorOrbitInvariants_eq_subsetDeletion_ker
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let w := coordinatePairWedge p c
    Submodule.map (exteriorTensorDiagonal (k + 1))
      ((compactExteriorTensorOrbitSpan (k + 1) (w ⊗ₜ[ℂ] w)).toSubmodule ⊓
        Representation.invariants (k := ℂ) (G := D) (V := W[k + 1] ⊗[ℂ] W[k + 1])
          (compactExteriorTensorSignRepresentation (k + 1))) =
      LinearMap.ker (subsetDeletion (ι := ι) k) := by
  intro w
  refine le_antisymm ?_
    (subsetDeletion_ker_le_diagonal_compactExteriorTensorOrbitInvariants k p c hc hcard)
  rw [Submodule.map_le_iff_le_comap]
  exact inf_le_left.trans (compactExteriorTensorOrbitSpan_le_comap_subsetDeletion k p c hc)


/-- Outside middle degree the diagonal map identifies the sign-fixed
subspace of the isotropic compact orbit with the deletion kernel.

Blueprint: unitary_shimura.exterior_tensor_orbit_deletion
-/
def compactExteriorTensorOrbitSignInvariantsEquivDeletionKernel
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) (hcard : 2 * (k + 1) < Fintype.card ι) :
    let w := coordinatePairWedge p c
    let U := (compactExteriorTensorOrbitSpan (k + 1) (w ⊗ₜ[ℂ] w)).toSubmodule ⊓
      Representation.invariants (k := ℂ) (G := D) (V := W[k + 1] ⊗[ℂ] W[k + 1])
        (compactExteriorTensorSignRepresentation (k + 1))
    U ≃ₗ[ℂ] LinearMap.ker (subsetDeletion (ι := ι) k) := by
  intro w U
  let d := exteriorTensorDiagonal (ι := ι) (k + 1)
  have hU : Submodule.map d U = LinearMap.ker (subsetDeletion (ι := ι) k) :=
    diagonal_compactExteriorTensorOrbitInvariants_eq_subsetDeletion_ker k p c hc hcard.le
  let f : U →ₗ[ℂ] LinearMap.ker (subsetDeletion (ι := ι) k) :=
    (d.comp U.subtype).codRestrict _ fun x ↦ by
      rw [← hU]
      exact ⟨x.val, x.property, rfl⟩
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    exact exteriorTensorDiagonal_injOn_sign_invariants hcard.ne.symm
      x.property.2 y.property.2 (congrArg Subtype.val he)
  · intro y
    have hy : y.val ∈ Submodule.map d U := by
      rw [hU]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end Langlands.RealCoveringGroups
