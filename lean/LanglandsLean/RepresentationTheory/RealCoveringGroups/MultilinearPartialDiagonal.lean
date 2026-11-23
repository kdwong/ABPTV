import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPolarization
import Mathlib.GroupTheory.Perm.Support

/-! # Polarization in a prescribed set of arguments

For a symmetric multilinear form, fixing some arguments leaves a symmetric
multilinear form in the remaining arguments. Vanishing on the diagonal
of a linear subspace therefore implies vanishing on arbitrary tuples in
that subspace. This lemma is used in the restriction of invariant forms
to a Cartan subalgebra.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Polarization in the arguments outside `s`, with the arguments in `s`
fixed at their prescribed values. -/
theorem symmetricMultilinear_eq_zero_of_partial_diagonal
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ)
    (hB : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V), B (v ∘ σ) = B v)
    (s : Finset (Fin n)) (A : Submodule ℂ V) (x : Fin n → V)
    (hx : ∀ i, i ∉ s → x i ∈ A)
    (hdiag : ∀ H : A, B (fun i ↦ if i ∈ s then x i else (H : V)) = 0) :
    B x = 0 := by
  classical
  let p : Fin n → Prop := fun i ↦ i ∉ s
  let J := {i : Fin n // p i}
  let e := Fintype.equivFin J
  let C₀ : MultilinearMap ℂ (fun _ : J ↦ A) ℂ :=
    (B.domDomRestrict p (fun i ↦ x i)).compLinearMap (fun _ ↦ A.subtype)
  let C := C₀.domDomCongr e
  have hC (v : Fin (Fintype.card J) → A) :
      C v = B (fun i ↦ if hi : p i then (v (e ⟨i, hi⟩) : V) else x i) := rfl
  have hCsym (σ : Equiv.Perm (Fin (Fintype.card J)))
      (v : Fin (Fintype.card J) → A) : C (v ∘ σ) = C v := by
    let u : Equiv.Perm J := e.trans (σ.trans e.symm)
    let q : Equiv.Perm (Fin n) := u.ofSubtype
    let z (i : Fin n) := if hi : p i then (v (e ⟨i, hi⟩) : V) else x i
    have hz : (fun i ↦ if hi : p i then ((v ∘ σ) (e ⟨i, hi⟩) : V) else x i) =
        z ∘ q := by
      funext i
      by_cases hi : p i
      · have hqi : q i = (u ⟨i, hi⟩ : Fin n) :=
          Equiv.Perm.ofSubtype_apply_of_mem u hi
        rw [Function.comp_apply, hqi]
        dsimp only [z]
        rw [dif_pos hi, dif_pos (u ⟨i, hi⟩).property]
        congr 1
        change v (σ (e ⟨i, hi⟩)) = v (e (e.symm (σ (e ⟨i, hi⟩))))
        rw [e.apply_symm_apply]
      · have hqi : q i = i := Equiv.Perm.ofSubtype_apply_of_not_mem u hi
        simp only [Function.comp_apply, hqi, z, dif_neg hi]
    rw [hC, hC, hz]
    exact hB q z
  have hCdiag (H : A) : C (fun _ ↦ H) = 0 := by
    rw [hC]
    convert hdiag H using 1
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp only [p, hi, not_true_eq_false, not_false_eq_true,
      dite_true, dite_false, ite_true, ite_false]
  let v : Fin (Fintype.card J) → A :=
    fun j ↦ ⟨x (e.symm j), hx (e.symm j) (e.symm j).property⟩
  have hv : C v = 0 := by
    apply symmetricMultilinear_eq_zero_of_diagonal_integer_combinations C hCsym v
    intro z
    exact hCdiag (∑ i, (z i : ℂ) • v i)
  rw [hC] at hv
  convert hv using 1
  congr 1
  funext i
  by_cases hi : p i
  · rw [dif_pos hi]
    change x i = x ((e.symm (e ⟨i, hi⟩) : J) : Fin n)
    rw [e.symm_apply_apply]
  · rw [dif_neg hi]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.symmetricMultilinear_eq_zero_of_partial_diagonal
