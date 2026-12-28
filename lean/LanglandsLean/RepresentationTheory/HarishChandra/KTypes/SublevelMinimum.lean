import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirSublevel
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Existence of a least compact eigenvalue -/

noncomputable section

open Module.End

namespace Langlands.HarishChandra.Casimir

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

variable {Z : ι → Module.End ℂ V} {S : Set V}

/-- A real eigenvector of sufficiently small eigenvalue belongs to the sublevel.

Blueprint: harish_chandra.sublevel_minimum
-/
theorem mem_sublevel {r b : ℝ} (hr : r ≤ b) {x : V}
    (hx : laplacian Z x = (r : ℂ) • x) : x ∈ sublevel Z b :=
  (le_iSup₂_of_le r hr le_rfl : (laplacian Z).eigenspace (r : ℂ) ≤ sublevel Z b)
    (mem_eigenspace_iff.mpr hx)

/-- With finite spectral sublevels every nonempty set of actual real
eigenvalues of the compact Casimir has a least element.

Blueprint: harish_chandra.sublevel_minimum
-/
theorem least_real (hf : ∀ b, Module.Finite ℂ (sublevel Z b))
    (hs : ∃ b : ℝ, ∃ x ∈ S, x ≠ 0 ∧ laplacian Z x = (b : ℂ) • x) :
    ∃ r : ℝ, (∃ x ∈ S, x ≠ 0 ∧ laplacian Z x = (r : ℂ) • x) ∧
      ∀ a : ℝ, ∀ y ∈ S, y ≠ 0 → laplacian Z y = (a : ℂ) • y → r ≤ a := by
  obtain ⟨b,hb⟩ := hs
  let T := {a : ℝ | a ≤ b ∧ ∃ x ∈ S, x ≠ 0 ∧ laplacian Z x = (a : ℂ) • x}
  have ht (a : T) := a.property.2
  choose x _hxS hx he using ht
  let v : T → sublevel Z b := fun a ↦ ⟨x a,mem_sublevel a.property.1 (he a)⟩
  have hv : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp (sublevel Z b).subtype
      ((laplacian Z).eigenvectors_linearIndependent' (fun a : T ↦ (a.val : ℂ))
        (Complex.ofReal_injective.comp Subtype.val_injective) _ ?_)
    exact fun a ↦ ⟨mem_eigenspace_iff.mpr (he a),hx a⟩
  have := hf b
  have htfin : T.Finite := Set.finite_coe_iff.mp hv.finite
  obtain ⟨r,hr,hm⟩ := Set.exists_min_image T id htfin ⟨b,le_rfl,hb⟩
  refine ⟨r,hr.2,fun a y hy hn he ↦ ?_⟩
  rcases le_total a b with hab | hba
  · exact hm a ⟨hab,y,hy,hn,he⟩
  exact hr.1.trans hba

end Langlands.HarishChandra.Casimir
