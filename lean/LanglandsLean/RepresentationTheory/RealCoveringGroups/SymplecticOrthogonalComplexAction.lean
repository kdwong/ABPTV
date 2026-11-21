import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCoordinateRotations
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RepresentationTheory.Basic

/-! # The complex coordinate action of the compact symplectic matrix subgroup

Home node: unitary_shimura.symplectic_orthogonal_complex_action.
-/

noncomputable section

open Matrix
open scoped Matrix TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "J₀" => Matrix.J ι ℝ
local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

/-- The subgroup of the real symplectic group consisting of orthogonal matrices.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
def symplecticOrthogonalSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.symplecticGroup ι ℝ) where
  carrier := {g | (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ}
  one_mem' := (Matrix.orthogonalGroup (ι ⊕ ι) ℝ).one_mem
  mul_mem' := fun hg hh ↦ (Matrix.orthogonalGroup (ι ⊕ ι) ℝ).mul_mem hg hh
  inv_mem' := by
    intro g hg
    change (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ at hg
    have h₁ := (Matrix.mem_orthogonalGroup_iff (A := (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).mp hg
    have h₂ := (Matrix.mem_orthogonalGroup_iff' (A := (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))).mp hg
    have hgi : (↑g⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ := by
      rw [SymplecticGroup.coe_inv', Matrix.inv_eq_right_inv h₁]
    change (↑g⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ
    rw [hgi, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact h₂

local notation "KC" => (symplecticOrthogonalSubgroup ι : Type _)

private theorem symplecticOrthogonal_commute_J (g : KC) :
    Commute (g.val : R) J₀ := by
  have hp := SymplecticGroup.mem_iff.mp g.val.property
  have ho := (Matrix.mem_orthogonalGroup_iff' (A := (g.val : R))).mp g.property
  have h := congrArg (fun A : R ↦ A * (g.val : R)) hp
  rwa [Matrix.mul_assoc ((g.val : R) * J₀), ho, Matrix.mul_one] at h

/-- The orthogonal symplectic subgroup is the centralizer in the symplectic
group of the matrix of the standard symplectic form.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonalSubgroup_eq_centralizer_symJ :
    symplecticOrthogonalSubgroup ι =
      Subgroup.centralizer ({SymplecticGroup.symJ ι ℝ} : Set Sp) := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    apply Subtype.ext
    exact (symplecticOrthogonal_commute_J ⟨g, hg⟩).eq
  · intro hg
    have hcomm : (g : R) * J₀ = J₀ * (g : R) := congrArg Subtype.val hg
    have hform := SymplecticGroup.mem_iff'.mp g.property
    change (g : R) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ
    rw [Matrix.mem_orthogonalGroup_iff']
    have hJ : J₀ * (-J₀) = 1 := by rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc] at hform
    have h := congrArg (fun X : R ↦ X * (-J₀)) hform
    rwa [Matrix.mul_assoc, hJ, Matrix.mul_one] at h

private theorem symplecticOrthogonal_fromBlocks (g : KC) :
    (g.val : R) = fromBlocks (g.val : R).toBlocks₁₁ (-(g.val : R).toBlocks₂₁)
      (g.val : R).toBlocks₂₁ (g.val : R).toBlocks₁₁ := by
  let X : R := g.val
  have h := (symplecticOrthogonal_commute_J g).eq
  change X * J₀ = J₀ * X at h
  rw [show J₀ = fromBlocks 0 (-1) 1 0 from rfl,
    ← fromBlocks_toBlocks X, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero] at h
  exact (fromBlocks_toBlocks X).symm.trans (by rw [h.1, h.2.2.1])

private def complexBlocks (A B : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  A.map (algebraMap ℝ ℂ) + Complex.I • B.map (algebraMap ℝ ℂ)

private theorem complexBlocks_mul (A B C D : Matrix ι ι ℝ) :
    complexBlocks (A * C - B * D) (B * C + A * D) =
      complexBlocks A B * complexBlocks C D := by
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := (algebraMap ℝ ℂ).mapMatrix
  change f (A * C - B * D) + Complex.I • f (B * C + A * D) =
    (f A + Complex.I • f B) * (f C + Complex.I • f D)
  simp only [map_sub, map_add, map_mul, smul_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- In the complex coordinates \(x+iy\), the real block matrix with rows
\((A,-B)\) and \((B,A)\) acts by \(A+iB\).

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
def symplecticOrthogonalComplexMatrix : KC →* Matrix ι ι ℂ where
  toFun g := complexBlocks (g.val : R).toBlocks₁₁ (g.val : R).toBlocks₂₁
  map_one' := by
    change complexBlocks (1 : R).toBlocks₁₁ (1 : R).toBlocks₂₁ = _
    have h₁ : (1 : R).toBlocks₁₁ = 1 := by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have h₂ : (1 : R).toBlocks₂₁ = 0 := by ext i j; simp [Matrix.toBlocks₂₁]
    rw [h₁, h₂]
    simp [complexBlocks]
  map_mul' g h := by
    let X : R := g.val
    let Y : R := h.val
    change complexBlocks (X * Y).toBlocks₁₁ (X * Y).toBlocks₂₁ =
      complexBlocks X.toBlocks₁₁ X.toBlocks₂₁ * complexBlocks Y.toBlocks₁₁ Y.toBlocks₂₁
    have hXY : X * Y = fromBlocks (X.toBlocks₁₁ * Y.toBlocks₁₁ - X.toBlocks₂₁ * Y.toBlocks₂₁)
        (X.toBlocks₁₁ * -Y.toBlocks₂₁ + -X.toBlocks₂₁ * Y.toBlocks₁₁)
        (X.toBlocks₂₁ * Y.toBlocks₁₁ + X.toBlocks₁₁ * Y.toBlocks₂₁)
        (X.toBlocks₂₁ * -Y.toBlocks₂₁ + X.toBlocks₁₁ * Y.toBlocks₁₁) := by
      rw [show X * Y = fromBlocks X.toBlocks₁₁ (-X.toBlocks₂₁) X.toBlocks₂₁ X.toBlocks₁₁ *
          fromBlocks Y.toBlocks₁₁ (-Y.toBlocks₂₁) Y.toBlocks₂₁ Y.toBlocks₁₁ from
        congrArg₂ (· * ·) (symplecticOrthogonal_fromBlocks g) (symplecticOrthogonal_fromBlocks h)]
      rw [fromBlocks_multiply, Matrix.neg_mul, ← sub_eq_add_neg]
    rw [hXY]
    exact complexBlocks_mul _ _ _ _


/-- The real and imaginary parts of the complex coordinate matrix are
the upper-left and lower-left real blocks.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonalComplexMatrix_entry (g : KC) (i j : ι) :
    symplecticOrthogonalComplexMatrix g i j =
      ((g.val.val (Sum.inl i) (Sum.inl j) : ℝ) : ℂ) +
        Complex.I * ((g.val.val (Sum.inr i) (Sum.inl j) : ℝ) : ℂ) := rfl

/-- The complex coordinate matrix determines the real compact symplectic matrix.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonalComplexMatrix_injective :
    Function.Injective (symplecticOrthogonalComplexMatrix (ι := ι)) := by
  intro g h he
  have h₁ (i j : ι) : g.val.val (.inl i) (.inl j) = h.val.val (.inl i) (.inl j) := by
    have e := congrArg (fun B : Matrix ι ι ℂ ↦ (B i j).re) he
    simpa [symplecticOrthogonalComplexMatrix_entry, Complex.mul_re] using e
  have h₂ (i j : ι) : g.val.val (.inr i) (.inl j) = h.val.val (.inr i) (.inl j) := by
    have e := congrArg (fun B : Matrix ι ι ℂ ↦ (B i j).im) he
    simpa [symplecticOrthogonalComplexMatrix_entry, Complex.mul_im] using e
  have hb₁ : (g.val : R).toBlocks₁₁ = (h.val : R).toBlocks₁₁ := by
    ext i j
    exact h₁ i j
  have hb₂ : (g.val : R).toBlocks₂₁ = (h.val : R).toBlocks₂₁ := by
    ext i j
    exact h₂ i j
  apply Subtype.ext
  apply Subtype.ext
  exact (symplecticOrthogonal_fromBlocks g).trans (by
    rw [hb₁, hb₂]
    exact (symplecticOrthogonal_fromBlocks h).symm)


/-- The second family of real columns is obtained from the first by
multiplication by the standard complex structure.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonal_column_pair (g : KC) (i j : ι) :
    g.val.val (Sum.inr i) (Sum.inr j) = g.val.val (Sum.inl i) (Sum.inl j) ∧
    g.val.val (Sum.inl i) (Sum.inr j) = -g.val.val (Sum.inr i) (Sum.inl j) := by
  let X : R := g.val
  have h := symplecticOrthogonal_fromBlocks g
  change X = fromBlocks X.toBlocks₁₁ (-X.toBlocks₂₁) X.toBlocks₂₁ X.toBlocks₁₁ at h
  exact ⟨congrArg (fun Y : R ↦ Y (Sum.inr i) (Sum.inr j)) h,
    congrArg (fun Y : R ↦ Y (Sum.inl i) (Sum.inr j)) h⟩

/-- A family of real compact coordinate rotations is orthogonal.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticCoordinateRotations_mem_orthogonal (t : ι → ℝ) :
    symplecticCoordinateRotations (Multiplicative.ofAdd t) ∈ symplecticOrthogonalSubgroup ι := by
  change ((symplecticCoordinateRotations (Multiplicative.ofAdd t) : Sp) : R) ∈
    Matrix.orthogonalGroup (ι ⊕ ι) ℝ
  rw [Matrix.mem_orthogonalGroup_iff, symplecticCoordinateRotations_coe, fromBlocks_transpose,
    fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  simp only [diagonal_transpose, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    ← sub_eq_add_neg, Matrix.diagonal_mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, add_comm, mul_comm, ← pow_two]

/-- The complex matrix of a compact coordinate rotation is diagonal, with
entry \(\cos t_i+i\sin t_i\) on coordinate \(i\).

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonalComplexMatrix_coordinateRotations (t : ι → ℝ) :
    symplecticOrthogonalComplexMatrix
      ⟨symplecticCoordinateRotations (Multiplicative.ofAdd t),
        symplecticCoordinateRotations_mem_orthogonal t⟩ =
      diagonal (fun i ↦ (Real.cos (t i) : ℂ) + Complex.I * (Real.sin (t i) : ℂ)) := by
  change complexBlocks ((symplecticCoordinateRotations (Multiplicative.ofAdd t) : Sp) : R).toBlocks₁₁
    ((symplecticCoordinateRotations (Multiplicative.ofAdd t) : Sp) : R).toBlocks₂₁ = _
  rw [symplecticCoordinateRotations_coe]
  ext i j
  by_cases hij : i = j <;> simp [complexBlocks, hij, smul_eq_mul]


/-- Every independent diagonal sign occurs in the complex coordinate action
of the compact symplectic subgroup.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem exists_symplecticOrthogonalComplexMatrix_diagonalSigns (d : ι → ℤˣ) :
    ∃ g : KC, symplecticOrthogonalComplexMatrix g = diagonal (fun i ↦ ((d i : ℤ) : ℂ)) := by
  let t (i : ι) : ℝ := if d i = 1 then 0 else Real.pi
  refine ⟨⟨symplecticCoordinateRotations (Multiplicative.ofAdd t),
    symplecticCoordinateRotations_mem_orthogonal t⟩, ?_⟩
  rw [symplecticOrthogonalComplexMatrix_coordinateRotations]
  congr 1
  funext i
  rcases Int.units_eq_one_or (d i) with h | h <;>
    norm_num [t, h, Real.cos_pi, Real.sin_pi]

/-- A quarter rotation on one real coordinate plane acts in the complex
coordinates by multiplication by \(i\) on that line.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonalComplexMatrix_quarterRotation (i : ι) :
    let t := Pi.single i (Real.pi / 2)
    symplecticOrthogonalComplexMatrix
      ⟨symplecticCoordinateRotations (Multiplicative.ofAdd t),
        symplecticCoordinateRotations_mem_orthogonal t⟩ =
      diagonal (fun j ↦ if j = i then Complex.I else 1) := by
  intro t
  rw [symplecticOrthogonalComplexMatrix_coordinateRotations]
  congr 1
  funext j
  by_cases h : j = i <;>
    simp [t, h, Real.cos_pi_div_two, Real.sin_pi_div_two]


/-- The simultaneous permutation of the two real coordinate sets is a
compact symplectic matrix, with its ordinary permutation matrix in
the complex coordinates.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem exists_symplecticOrthogonalComplexMatrix_permutation (σ : Equiv.Perm ι) :
    ∃ g : KC, symplecticOrthogonalComplexMatrix g = σ⁻¹.permMatrix ℂ := by
  let P := σ⁻¹.permMatrix ℝ
  have hP : P * Pᵀ = 1 := by
    dsimp only [P]
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  let g : Sp := ⟨fromBlocks P 0 0 P, by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    have hPt : Pᵀ * P = 1 := by
      dsimp only [P]
      rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    simp [hPt]⟩
  have hg : g ∈ symplecticOrthogonalSubgroup ι := by
    change (g : R) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ
    rw [Matrix.mem_orthogonalGroup_iff]
    change fromBlocks P 0 0 P * (fromBlocks P 0 0 P)ᵀ = 1
    simp [fromBlocks_transpose, fromBlocks_multiply, hP, fromBlocks_one]
  refine ⟨⟨g, hg⟩, ?_⟩
  change complexBlocks P 0 = _
  ext i j
  simp [complexBlocks, P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite]

/-- The actual compact diagonal symplectic matrices have exactly the
independent diagonal signs as their complex coordinate matrices.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem symplecticOrthogonalComplexMatrix_diagonal_range :
    (symplecticOrthogonalComplexMatrix (ι := ι)) ''
        {g : KC | (g.val : R).IsDiag} =
      Set.range (fun d : ι → ℤˣ ↦ diagonal (fun i ↦ ((d i : ℤ) : ℂ))) := by
  ext Z
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h := (mem_range_symplecticCorootSigns_iff g.val).mpr
      ⟨hg, (Matrix.mem_orthogonalGroup_iff (ι ⊕ ι) ℝ).mp g.property⟩
    obtain ⟨x, hx⟩ := h
    refine ⟨fun i ↦ (-1 : ℤˣ) ^ x.toAdd i, ?_⟩
    change _ = complexBlocks (g.val : R).toBlocks₁₁ (g.val : R).toBlocks₂₁
    have hx' := congrArg (fun a : Sp ↦ (a : R)) hx
    rw [show x = Multiplicative.ofAdd x.toAdd from rfl, symplecticCorootSigns_coe] at hx'
    rw [← hx']
    ext i j
    by_cases hij : i = j
    · subst i
      let u : ℤˣ := (-1) ^ x.toAdd j
      let f : ℤ →+* ℝ := Int.castRingHom ℝ
      have hneg : Units.map f.toMonoidHom (-1 : ℤˣ) = (-1 : ℝˣ) := by
        apply Units.ext
        norm_num [f]
      have hcast : ((u : ℤ) : ℝ) = ((-1 : ℝˣ) ^ x.toAdd j : ℝˣ).val := by
        change (Units.map f.toMonoidHom u).val = _
        rw [show u = (-1 : ℤˣ) ^ x.toAdd j from rfl, map_zpow, hneg]
      simp only [complexBlocks, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.map_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply_eq,
        Matrix.of_apply, Matrix.zero_apply, map_zero, mul_zero, add_zero]
      change ((u : ℤ) : ℂ) = (algebraMap ℝ ℂ) _
      rw [← hcast, map_intCast]
    · simp [complexBlocks, hij]
  · rintro ⟨d, rfl⟩
    let t (i : ι) : ℝ := if d i = 1 then 0 else Real.pi
    let g : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd t),
      symplecticCoordinateRotations_mem_orthogonal t⟩
    refine ⟨g, ?_, ?_⟩
    · change ((symplecticCoordinateRotations (Multiplicative.ofAdd t) : Sp) : R).IsDiag
      rw [symplecticCoordinateRotations_coe]
      have hz (i : ι) : Real.sin (t i) = 0 := by
        by_cases hi : d i = 1 <;> simp [t, hi, Real.sin_pi]
      rw [show (fun i ↦ Real.sin (t i)) = 0 from funext hz]
      simpa only [show diagonal (0 : ι → ℝ) = 0 from Matrix.diagonal_zero, neg_zero] using
        (Matrix.isDiag_diagonal (fun i ↦ Real.cos (t i))).fromBlocks
          (Matrix.isDiag_diagonal (fun i ↦ Real.cos (t i)))
    · change symplecticOrthogonalComplexMatrix ⟨_, symplecticCoordinateRotations_mem_orthogonal t⟩ = _
      rw [symplecticOrthogonalComplexMatrix_coordinateRotations]
      congr 1
      funext i
      rcases Int.units_eq_one_or (d i) with h | h <;>
        norm_num [t, h, Real.cos_pi, Real.sin_pi]

/-- The exterior power of the defining complex action of the compact
symplectic subgroup.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
def symplecticCompactExteriorPowerRepresentation (k : ℕ) : Representation ℂ KC (⋀[ℂ]^k (ι → ℂ)) where
  toFun g := exteriorPower.map k (symplecticOrthogonalComplexMatrix g).toLin'
  map_one' := by
    change exteriorPower.map k (symplecticOrthogonalComplexMatrix (1 : KC)).toLin' = LinearMap.id
    rw [map_one, Matrix.toLin'_one, exteriorPower.map_id]
  map_mul' g h := by
    change exteriorPower.map k (symplecticOrthogonalComplexMatrix (g * h)).toLin' =
      exteriorPower.map k (symplecticOrthogonalComplexMatrix g).toLin' *
        exteriorPower.map k (symplecticOrthogonalComplexMatrix h).toLin'
    rw [map_mul, Matrix.toLin'_mul, exteriorPower.map_comp]
    rfl

/-- The tensor square of the defining exterior-power representation.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
def symplecticCompactExteriorTensorRepresentation (k : ℕ) : Representation ℂ KC ((⋀[ℂ]^k (ι → ℂ)) ⊗[ℂ] (⋀[ℂ]^k (ι → ℂ))) :=
  (symplecticCompactExteriorPowerRepresentation k).tprod
    (symplecticCompactExteriorPowerRepresentation k)

end Langlands.RealCoveringGroups

