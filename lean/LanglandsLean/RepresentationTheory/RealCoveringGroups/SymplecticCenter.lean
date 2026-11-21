import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-!
# The center of the symplectic group

The center is computed in Mathlib's symplectic matrix group over a field using
the upper and lower unipotent elements with symmetric off-diagonal block.
-/

open Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k : Type*} [Field k]

private def symplecticUpper (S : Matrix ι ι k) (hS : Sᵀ = S) :
    symplecticGroup ι k :=
  ⟨fromBlocks 1 S 0 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [hS]⟩

private def symplecticLower (S : Matrix ι ι k) (hS : Sᵀ = S) :
    symplecticGroup ι k :=
  ⟨fromBlocks 1 0 S 1, by
    rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [hS]⟩

/-- A symplectic matrix commuting with the upper symmetric unipotents
and the lower unipotent with identity block equals the identity or its negative.

Blueprint: unitary_shimura.symplectic_center
-/
theorem eq_one_or_neg_one_of_commutes_symplectic_unipotent_blocks (i₀ : ι)
    (g : symplecticGroup ι k)
    (hupper : ∀ S : Matrix ι ι k, Sᵀ = S → Commute g.val (fromBlocks 1 S 0 1))
    (hlower : Commute g.val (fromBlocks 1 0 1 1)) : g.val = 1 ∨ g.val = -1 := by
  let X : Matrix (ι ⊕ ι) (ι ⊕ ι) k := g
  let A := X.toBlocks₁₁
  let B := X.toBlocks₁₂
  let C := X.toBlocks₂₁
  let D := X.toBlocks₂₂
  have hX : X = fromBlocks A B C D := (fromBlocks_toBlocks X).symm
  have hu := (hupper 1 transpose_one).eq
  change X * fromBlocks 1 1 0 1 = fromBlocks 1 1 0 1 * X at hu
  rw [hX, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hu
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add] at hu
  have hC : C = 0 := add_left_cancel (hu.1.symm.trans (add_zero A).symm)
  have hD : D = A := by
    apply add_right_cancel (b := B)
    exact (add_comm D B).trans hu.2.1.symm
  have hl := hlower.eq
  change X * fromBlocks 1 0 1 1 = fromBlocks 1 0 1 1 * X at hl
  rw [hX, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hl
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add] at hl
  have hB : B = 0 := add_left_cancel (hl.1.trans (add_zero A).symm)
  have hblocks : X = fromBlocks A 0 0 A := by rw [hX, hB, hC, hD]
  have hA (S : Matrix ι ι k) (hS : Sᵀ = S) : A * S = S * A := by
    have h := (hupper S hS).eq
    change X * fromBlocks 1 S 0 1 = fromBlocks 1 S 0 1 * X at h
    rw [hblocks, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simpa only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using h.2.1
  have hoff (i j : ι) (hij : i ≠ j) : A i j = 0 := by
    have h := hA (Matrix.single j j 1) (by simp)
    have h' := congrArg (fun M : Matrix ι ι k ↦ M i j) h
    simpa [hij] using h'
  have hdiag (i j : ι) : A i i = A j j := by
    by_cases hij : i = j
    · subst j
      rfl
    · have h := hA (Matrix.single i j 1 + Matrix.single j i 1) (by simp [add_comm])
      have h' := congrArg (fun M : Matrix ι ι k ↦ M i j) h
      simpa [Matrix.mul_add, Matrix.add_mul, hij, Ne.symm hij] using h'
  let c := A i₀ i₀
  have hs : A = c • (1 : Matrix ι ι k) := by
    ext i j
    by_cases h : i = j
    · subst j
      simpa [c] using hdiag i i₀
    · simp [h, hoff i j h]
  have hsX : X = c • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) k) := by
    rw [hblocks, hs]
    calc
      _ = c • fromBlocks (1 : Matrix ι ι k) 0 0 1 := by rw [fromBlocks_smul, smul_zero]
      _ = c • 1 := by rw [fromBlocks_one]
  have hj : X * Matrix.J ι k * Xᵀ = Matrix.J ι k := SymplecticGroup.mem_iff.mp g.property
  rw [hsX, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, one_mul,
    Matrix.mul_smul, mul_one, smul_smul] at hj
  have he := congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) k ↦ M (Sum.inr i₀) (Sum.inl i₀)) hj
  have hc : c ^ 2 = 1 := by
    simpa [Matrix.J, Matrix.fromBlocks, smul_eq_mul, pow_two] using he
  change X = 1 ∨ X = -1
  rcases sq_eq_one_iff.mp hc with hc | hc
  · exact Or.inl (hsX.trans (by rw [hc, one_smul]))
  · exact Or.inr (hsX.trans (by rw [hc, neg_one_smul]))

/-- The center of a symplectic group of positive rank over a field consists
of the identity and its negative.

Blueprint: unitary_shimura.symplectic_center
-/
theorem mem_center_symplecticGroup_iff (i₀ : ι) (g : symplecticGroup ι k) :
    g ∈ Subgroup.center (symplecticGroup ι k) ↔
      (g : Matrix (ι ⊕ ι) (ι ⊕ ι) k) = 1 ∨
        (g : Matrix (ι ⊕ ι) (ι ⊕ ι) k) = -1 := by
  constructor
  · intro hg
    have hcomm (u : symplecticGroup ι k) : Commute g.val u.val :=
      congrArg Subtype.val ((Subgroup.mem_center_iff.mp hg u).symm)
    exact eq_one_or_neg_one_of_commutes_symplectic_unipotent_blocks i₀ g
      (fun S hS ↦ hcomm (symplecticUpper S hS)) (hcomm (symplecticLower 1 transpose_one))
  · intro hg
    apply Subgroup.mem_center_iff.mpr
    intro u
    apply Subtype.ext
    change u.val * g.val = g.val * u.val
    rcases hg with h | h <;> simp [h]

/-- In characteristic zero the positive-rank symplectic group has center of
order two.

Blueprint: unitary_shimura.symplectic_center
-/
theorem natCard_center_symplecticGroup [CharZero k] (i₀ : ι) :
    Nat.card (Subgroup.center (symplecticGroup ι k)) = 2 := by
  let z : symplecticGroup ι k := ⟨-1, by simp [SymplecticGroup.mem_iff]⟩
  let c : Subgroup.center (symplecticGroup ι k) :=
    ⟨z, (mem_center_symplecticGroup_iff i₀ z).mpr (Or.inr rfl)⟩
  have hc : c ≠ 1 := by
    intro h
    have hm := congrArg
      (fun x : Subgroup.center (symplecticGroup ι k) ↦
        (x.val.val : Matrix (ι ⊕ ι) (ι ⊕ ι) k) (Sum.inl i₀) (Sum.inl i₀)) h
    have h' : (-1 : k) = 1 := by simpa [c, z] using hm
    norm_num at h'
  let f : Bool → Subgroup.center (symplecticGroup ι k) := fun b ↦ if b then c else 1
  have hi : Function.Injective f := by
    intro b d h
    cases b <;> cases d <;> simp [f, hc, Ne.symm hc] at h ⊢
  have hs : Function.Surjective f := by
    intro x
    rcases (mem_center_symplecticGroup_iff i₀ x.val).mp x.property with h | h
    · exact ⟨false, Subtype.ext (Subtype.ext h.symm)⟩
    · exact ⟨true, Subtype.ext (Subtype.ext h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)]
  simp

/-- The center of the real symplectic group of positive rank consists of
the identity and its negative.

Blueprint: unitary_shimura.symplectic_center
-/
theorem mem_center_realSymplecticGroup_iff (i₀ : ι) (g : symplecticGroup ι ℝ) :
    g ∈ Subgroup.center (symplecticGroup ι ℝ) ↔
      (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = 1 ∨
        (g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = -1 :=
  mem_center_symplecticGroup_iff i₀ g

end Langlands.RealCoveringGroups
