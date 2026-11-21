import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan

/-! # Petiteness of the signed and two-row families for a prescribed based Weyl identification -/

noncomputable section

open Function Set Module RootPairing

namespace Langlands.RealCoveringGroups

section SignedWeylFamily

open Representation

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {n : ℕ}

private theorem cartanMatrix_C_ne_zero_iff_B {i j : Fin (n + 1)} :
    CartanMatrix.C (n + 1) i j ≠ 0 ↔ CartanMatrix.B (n + 1) i j ≠ 0 := by
  rw [← CartanMatrix.B_transpose]
  simp only [Matrix.transpose_apply, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- The signed and two-row families are petite for the same based
identification in types B and C. -/
theorem signedSubset_and_twoRow_petite_of_based_weylEquiv
    (e : b.support ≃ Fin (n + 1))
    (hC : (∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j)) ∨
          (∀ i j, b.cartanMatrix i j = CartanMatrix.C (n + 1) (e i) (e j)))
    (q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (typeBStandardSimpleReflection n (e i)) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2) :
    (∀ k, IsPetiteWeylRepresentation P b
      ((signedSubsetRepresentation (ι := Fin (n + 1)) k).comp q.symm.toMonoidHom)) ∧
    (∀ k, IsPetiteWeylRepresentation P b
      ((twoRowDeletionKernel (ι := Fin (n + 1)) k).toRepresentation.comp
        (SemidirectProduct.rightHom.comp q.symm.toMonoidHom))) := by
  rcases hC with hC | hC
  · constructor
    · intro k
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        (signedSubsetRepresentation k) typeB_signedSubset_pair_eq_zero
    · intro k
      apply petite_comp_subrepresentation P b
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        ((unsignedSubsetRepresentation (ι := Fin (n + 1)) (k + 1)).comp
          SemidirectProduct.rightHom) typeB_unsignedSubset_pair_eq_zero
  · constructor
    · intro k
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        (signedSubsetRepresentation k) (fun i j hij hc ↦
          typeB_signedSubset_pair_eq_zero i j hij (cartanMatrix_C_ne_zero_iff_B.mp hc))
    · intro k
      apply petite_comp_subrepresentation P b
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        ((unsignedSubsetRepresentation (ι := Fin (n + 1)) (k + 1)).comp
          SemidirectProduct.rightHom) (fun i j hij hc ↦
          typeB_unsignedSubset_pair_eq_zero i j hij (cartanMatrix_C_ne_zero_iff_B.mp hc))

end SignedWeylFamily

end Langlands.RealCoveringGroups
