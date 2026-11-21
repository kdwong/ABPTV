import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitDeletion

/-! # Complementary coordinates of a middle exterior tensor orbit

Home node: unitary_shimura.exterior_tensor_orbit_middle.
-/

noncomputable section

open Matrix Module Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "K" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "e[" j "]" => Basis.exteriorPower j (Pi.basisFun ℂ ι)
local notation "b[" j "]" => Basis.tensorProduct e[j] e[j]
local notation "J[" j "]" => (Fin j ⊕ Fin j)
local notation "D" => (determinantOneDiagonalSigns ι : Type _)

private def frameMatrix {j : ℕ} (a : J[j] ≃ ι) (v z : Fin j → ι → ℂ) :
    Matrix J[j] J[j] ℂ :=
  Matrix.of fun i l ↦ Sum.elim v z i (a l)

private def permutationSignComplex {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem permutationSignComplex_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) : permutationSignComplex σ ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero _)

omit [DecidableEq ι] [LinearOrder ι] in
private theorem frameMatrix_gram_entry {j : ℕ} (a : J[j] ≃ ι)
    (v z u : Fin j → ι → ℂ) (i l : J[j]) :
    (frameMatrix a v z * (frameMatrix a v u)ᵀ) i l =
      (Sum.elim v z i) ⬝ᵥ (Sum.elim v u l) := by
  rw [Matrix.mul_apply, dotProduct]
  exact Equiv.sum_comp a (fun x ↦ Sum.elim v z i x * Sum.elim v u l x)

omit [DecidableEq ι] [LinearOrder ι] in
private theorem frameMatrix_gram_det {j : ℕ} (a : J[j] ≃ ι)
    (v z u : Fin j → ι → ℂ) (hv : ∀ i l, v i ⬝ᵥ v l = 0)
    (hvu : ∀ i l, v i ⬝ᵥ u l = if i = l then 2 else 0) :
    permutationSignComplex (Equiv.sumComm (Fin j) (Fin j)) *
      ((frameMatrix a v z).det * (frameMatrix a v u).det) =
        (2 : ℂ)^j * (Matrix.of fun i l ↦ z i ⬝ᵥ v l).det := by
  let σ := Equiv.sumComm (Fin j) (Fin j)
  have he :
      (frameMatrix a v z * (frameMatrix a v u)ᵀ).submatrix id σ =
        Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix (Fin j) (Fin j) ℂ))
          (0 : Matrix (Fin j) (Fin j) ℂ)
          (Matrix.of fun i l ↦ z i ⬝ᵥ u l) (Matrix.of fun i l ↦ z i ⬝ᵥ v l) := by
    ext i l
    cases i <;> cases l
    · simp [σ, frameMatrix_gram_entry, hvu, Matrix.one_apply]
    · simp [σ, frameMatrix_gram_entry, hv]
    · simp [σ, frameMatrix_gram_entry]
    · simp [σ, frameMatrix_gram_entry]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_permute', Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
  exact hd

omit [DecidableEq ι] [LinearOrder ι] in
private theorem frameMatrix_det_ne_zero {j : ℕ} (a : J[j] ≃ ι)
    (v u : Fin j → ι → ℂ) (hv : ∀ i l, v i ⬝ᵥ v l = 0)
    (hvu : ∀ i l, v i ⬝ᵥ u l = if i = l then 2 else 0) :
    (frameMatrix a v u).det ≠ 0 := by
  intro hz
  have hu : (Matrix.of fun i l ↦ u i ⬝ᵥ v l) =
      (2 : ℂ) • (1 : Matrix (Fin j) (Fin j) ℂ) := by
    ext i l
    rw [Matrix.of_apply, dotProduct_comm, hvu]
    simp [Matrix.one_apply, eq_comm]
  have hd := frameMatrix_gram_det a v u u hv hvu
  rw [hu, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hz, mul_zero, mul_zero] at hd
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) hd.symm

omit [LinearOrder ι] in
private theorem frameMatrix_map_det {j : ℕ} (a : J[j] ≃ ι)
    (B : Matrix ι ι ℂ) (v u : Fin j → ι → ℂ) :
    (frameMatrix a (fun i ↦ B.toLin' (v i)) (fun i ↦ B.toLin' (u i))).det =
      (frameMatrix a v u).det * B.det := by
  have he : frameMatrix a (fun i ↦ B.toLin' (v i)) (fun i ↦ B.toLin' (u i)) =
      frameMatrix a v u * (B.submatrix a a)ᵀ := by
    ext i l
    have he (i : J[j]) (x : ι) :
        Sum.elim (fun t ↦ B.toLin' (v t)) (fun t ↦ B.toLin' (u t)) i x =
          ∑ y : ι, B x y * Sum.elim v u i y := by
      cases i <;> rfl
    change Sum.elim (fun t ↦ B.toLin' (v t)) (fun t ↦ B.toLin' (u t)) i (a l) =
      (frameMatrix a v u * (B.submatrix a a)ᵀ) i l
    rw [he, Matrix.mul_apply, ← Equiv.sum_comp a (fun y ↦ B (a l) y * Sum.elim v u i y)]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _
  rw [he, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]

private def wedgeCoefficient {j : ℕ} (v : Fin j → ι → ℂ) (S : powersetCard ι j) : ℂ :=
  e[j].repr (exteriorPower.ιMulti ℂ j v) S

omit [DecidableEq ι] in
private theorem wedgeCoefficient_det {j : ℕ} (v : Fin j → ι → ℂ) (S : powersetCard ι j) :
    wedgeCoefficient v S =
      (Matrix.of fun i l ↦ v i (powersetCard.ofFinEmbEquiv.symm S l)).det := by
  simp only [wedgeCoefficient, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Basis.coord_apply, Pi.basisFun_repr]

private def complementColumns {j : ℕ} (h : j + j = Fintype.card ι)
    (S : powersetCard ι j) : J[j] ≃ ι := by
  let s := powersetCard.ofFinEmbEquiv.symm S
  let T := powersetCard.compl h S
  let t := powersetCard.ofFinEmbEquiv.symm T
  have hs (x : ι) : x ∈ Set.range s ↔ x ∈ S :=
    powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x
  have ht (x : ι) : x ∈ Set.range t ↔ x ∉ S :=
    (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x).trans powersetCard.mem_compl
  apply Equiv.ofBijective (Sum.elim t s)
  constructor
  · intro i l he
    cases i with
    | inl i =>
      cases l with
      | inl l => exact congrArg Sum.inl (t.injective he)
      | inr l => exact ((ht (s l)).mp ⟨i, he⟩ ((hs (s l)).mp ⟨l, rfl⟩)).elim
    | inr i =>
      cases l with
      | inl l => exact ((ht (s i)).mp ⟨l, he.symm⟩ ((hs (s i)).mp ⟨i, rfl⟩)).elim
      | inr l => exact congrArg Sum.inr (s.injective he)
  · intro x
    by_cases hS : x ∈ S
    · obtain ⟨i, hi⟩ := (hs x).mpr hS
      exact ⟨Sum.inr i, hi⟩
    · obtain ⟨i, hi⟩ := (ht x).mpr hS
      exact ⟨Sum.inl i, hi⟩

private theorem frameMatrix_coordinate_det {j : ℕ} (h : j + j = Fintype.card ι)
    (a : J[j] ≃ ι) (v : Fin j → ι → ℂ) (S : powersetCard ι j) :
    let s := powersetCard.ofFinEmbEquiv.symm S
    let z := fun i ↦ Pi.basisFun ℂ ι (s i)
    permutationSignComplex ((complementColumns h S).trans a.symm) * (frameMatrix a v z).det =
      wedgeCoefficient v (powersetCard.compl h S) := by
  intro s z
  let T := powersetCard.compl h S
  let t := powersetCard.ofFinEmbEquiv.symm T
  let σ := (complementColumns h S).trans a.symm
  have hσl (l : Fin j) : a (σ (Sum.inl l)) = t l := by
    change a (a.symm (t l)) = _
    exact a.apply_symm_apply _
  have hσr (l : Fin j) : a (σ (Sum.inr l)) = s l := by
    change a (a.symm (s l)) = _
    exact a.apply_symm_apply _
  have he : (frameMatrix a v z).submatrix id σ =
      Matrix.fromBlocks (Matrix.of fun i l ↦ v i (t l))
        (Matrix.of fun i l ↦ v i (s l))
        (0 : Matrix (Fin j) (Fin j) ℂ) (1 : Matrix (Fin j) (Fin j) ℂ) := by
    ext i l
    cases i with
    | inl i =>
      cases l with
      | inl l => exact congrArg (v i) (hσl l)
      | inr l => exact congrArg (v i) (hσr l)
    | inr i =>
      cases l with
      | inl l =>
        change z i (a (σ (Sum.inl l))) = 0
        rw [hσl]
        have hne : t l ≠ s i := by
          intro heq
          have ht : t l ∈ T :=
            (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨l, rfl⟩
          have hs : s i ∈ S :=
            (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨i, rfl⟩
          exact (powersetCard.mem_compl.mp ht) (heq.symm ▸ hs)
        simp [z, Pi.basisFun_apply, hne]
      | inr l =>
        change z i (a (σ (Sum.inr l))) = (1 : Matrix (Fin j) (Fin j) ℂ) i l
        rw [hσr]
        simp [z, Pi.basisFun_apply, Pi.single_apply, s.injective.eq_iff, Matrix.one_apply, eq_comm]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_permute', Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hd
  rw [wedgeCoefficient_det]
  exact hd

private theorem frameMatrix_complementary_coefficient {j : ℕ} (h : j + j = Fintype.card ι)
    (a : J[j] ≃ ι) (v u : Fin j → ι → ℂ) (hv : ∀ i l, v i ⬝ᵥ v l = 0)
    (hvu : ∀ i l, v i ⬝ᵥ u l = if i = l then 2 else 0) (S : powersetCard ι j) :
    permutationSignComplex (Equiv.sumComm (Fin j) (Fin j)) *
      (frameMatrix a v u).det * wedgeCoefficient v (powersetCard.compl h S) =
      permutationSignComplex ((complementColumns h S).trans a.symm) *
        (2 : ℂ)^j * wedgeCoefficient v S := by
  let s := powersetCard.ofFinEmbEquiv.symm S
  let z := fun i ↦ Pi.basisFun ℂ ι (s i)
  have hg := frameMatrix_gram_det a v z u hv hvu
  have hc := frameMatrix_coordinate_det h a v S
  have hs : (Matrix.of fun i l ↦ z i ⬝ᵥ v l).det = wedgeCoefficient v S := by
    rw [wedgeCoefficient_det, ← Matrix.det_transpose (Matrix.of fun i l ↦ z i ⬝ᵥ v l)]
    congr 1
    ext i l
    simp only [Matrix.transpose_apply, Matrix.of_apply, z, Pi.basisFun_apply, single_one_dotProduct]
    rfl
  rw [hs] at hg
  calc
    _ = permutationSignComplex ((complementColumns h S).trans a.symm) *
        (permutationSignComplex (Equiv.sumComm (Fin j) (Fin j)) *
          ((frameMatrix a v z).det * (frameMatrix a v u).det)) := by
      rw [← hc]
      ring
    _ = _ := by rw [hg]; ring


omit [LinearOrder ι] in
private theorem coordinatePairFactors_mixed {j : ℕ}
    (p : Fin j × Bool ↪ ι) (c : Fin j → ℂ) (hc : ∀ i, c i * c i = -1)
    (i l : Fin j) :
    (Pi.basisFun ℂ ι (p (i, false)) + c i • Pi.basisFun ℂ ι (p (i, true))) ⬝ᵥ
      (Pi.basisFun ℂ ι (p (l, false)) + (-c l) • Pi.basisFun ℂ ι (p (l, true))) =
        if i = l then 2 else 0 := by
  have hδ (a b : ι) : Pi.basisFun ℂ ι a ⬝ᵥ Pi.basisFun ℂ ι b =
      if a = b then 1 else 0 := by
    rw [Pi.basisFun_apply, Pi.basisFun_apply, single_one_dotProduct, Pi.single_apply]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hδ,
    p.injective.eq_iff, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, ite_false, zero_add, smul_eq_mul]
  by_cases h : i = l
  · subst l
    simp [hc]
    norm_num
  · simp [h]

set_option maxHeartbeats 1000000 in
/-- In middle degree, each complementary coordinate of the compact orbit
span is a fixed scalar multiple of its corresponding diagonal coordinate.

Blueprint: unitary_shimura.exterior_tensor_orbit_middle
-/
theorem compactExteriorTensorOrbit_middle_coordinate_relation {j : ℕ}
    (h : j + j = Fintype.card ι) (p : Fin j × Bool ↪ ι)
    (c : Fin j → ℂ) (hc : ∀ i, c i * c i = -1) :
    let w := coordinatePairWedge p c
    ∃ C : ℂ, C ≠ 0 ∧ ∃ d : powersetCard ι j → ℂ,
      ∀ x ∈ (compactExteriorTensorOrbitSpan j (w ⊗ₜ[ℂ] w)).toSubmodule,
        ∀ S, C * b[j].repr x (S, powersetCard.compl h S) =
          d S * b[j].repr x (S, S) := by
  intro w
  let v (i : Fin j) := Pi.basisFun ℂ ι (p (i, false)) + c i • Pi.basisFun ℂ ι (p (i, true))
  let u (i : Fin j) := Pi.basisFun ℂ ι (p (i, false)) + (-c i) • Pi.basisFun ℂ ι (p (i, true))
  have hv (i l : Fin j) : v i ⬝ᵥ v l = 0 := coordinatePairFactors_isotropic p c hc i l
  have hvu (i l : Fin j) : v i ⬝ᵥ u l = if i = l then 2 else 0 :=
    coordinatePairFactors_mixed p c hc i l
  let a : J[j] ≃ ι := Fintype.equivOfCardEq (by simpa using h)
  let ε := permutationSignComplex (Equiv.sumComm (Fin j) (Fin j))
  let C := ε * (frameMatrix a v u).det
  let d (S : powersetCard ι j) := permutationSignComplex ((complementColumns h S).trans a.symm) *
    (2 : ℂ)^j
  refine ⟨C, mul_ne_zero (permutationSignComplex_ne_zero _)
    (frameMatrix_det_ne_zero a v u hv hvu), d, ?_⟩
  intro x hx S
  let L := compactExteriorTensorOrbitSpan j (w ⊗ₜ[ℂ] w)
  let T := powersetCard.compl h S
  let F := C • b[j].coord (S, T) - d S • b[j].coord (S, S)
  have hL : L.toSubmodule ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    let B := g.val.map (algebraMap ℝ ℂ)
    let v' (i : Fin j) := B.toLin' (v i)
    let u' (i : Fin j) := B.toLin' (u i)
    have hv' (i l : Fin j) : v' i ⬝ᵥ v' l = 0 :=
      (specialOrthogonal_preserves_complex_dotProduct g (v i) (v l)).trans (hv i l)
    have hvu' (i l : Fin j) : v' i ⬝ᵥ u' l = if i = l then 2 else 0 :=
      (specialOrthogonal_preserves_complex_dotProduct g (v i) (u l)).trans (hvu i l)
    have hB : B.det = 1 := by
      change (((algebraMap ℝ ℂ).mapMatrix) g.val).det = 1
      rw [← RingHom.map_det, (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2, map_one]
    have hdet : (frameMatrix a v' u').det = (frameMatrix a v u).det := by
      rw [frameMatrix_map_det, hB, mul_one]
    have hcoef := frameMatrix_complementary_coefficient h a v' u' hv' hvu' S
    rw [hdet] at hcoef
    have hw : compactExteriorPowerRepresentation j g w = exteriorPower.ιMulti ℂ j v' := by
      change exteriorPower.map j B.toLin' (exteriorPower.ιMulti ℂ j v) = _
      rw [exteriorPower.map_apply_ιMulti]
      rfl
    change F (compactExteriorTensorRepresentation j g (w ⊗ₜ[ℂ] w)) = 0
    rw [compactExteriorTensorRepresentation, Representation.tprod_apply, TensorProduct.map_tmul, hw]
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, Basis.coord_apply,
      Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, sub_eq_zero]
    exact (mul_assoc C _ _).symm.trans
      ((congrArg (fun t : ℂ ↦ t * wedgeCoefficient v' S) hcoef).trans (mul_assoc (d S) _ _))
  simpa only [F, LinearMap.sub_apply, LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, sub_eq_zero]
    using (show F x = 0 from hL hx)

set_option maxHeartbeats 1000000 in
/-- The diagonal projection is injective on the sign-fixed part of each
middle-degree isotropic exterior tensor orbit.

Blueprint: unitary_shimura.exterior_tensor_orbit_middle
-/
theorem exteriorTensorDiagonal_injOn_middle_compactOrbitInvariants {j : ℕ}
    (h : j + j = Fintype.card ι) (p : Fin j × Bool ↪ ι)
    (c : Fin j → ℂ) (hc : ∀ i, c i * c i = -1) :
    let w := coordinatePairWedge p c
    Set.InjOn (exteriorTensorDiagonal (ι := ι) j)
      ((compactExteriorTensorOrbitSpan j (w ⊗ₜ[ℂ] w)).toSubmodule ⊓
        Representation.invariants (k := ℂ) (G := D) (V := V[j])
          (compactExteriorTensorSignRepresentation j) : Submodule ℂ V[j]) := by
  intro w x hx y hy he
  obtain ⟨C, hC, d, hd⟩ := compactExteriorTensorOrbit_middle_coordinate_relation h p c hc
  apply b[j].repr.injective
  apply Finsupp.ext
  rintro ⟨S, T⟩
  by_cases hST : S = T
  · subst T
    exact congrFun he S
  by_cases hcomp : T = powersetCard.compl h S
  · subst T
    apply mul_left_cancel₀ hC
    rw [hd x hx.1 S, hd y hy.1 S]
    exact congrArg (fun z : ℂ ↦ d S * z) (congrFun he S)
  · have hz (z : V[j])
        (hz : z ∈ Representation.invariants (k := ℂ) (G := D) (V := V[j])
          (compactExteriorTensorSignRepresentation j)) : b[j].repr z (S, T) = 0 := by
      by_contra hn
      rcases (mem_compactExteriorTensorSign_invariants_iff z).mp hz (S, T) hn with hEq | hComp
      · exact hST (Subtype.ext hEq)
      · exact hcomp (Subtype.ext hComp)
    rw [hz x hx.2, hz y hy.2]

end Langlands.RealCoveringGroups
