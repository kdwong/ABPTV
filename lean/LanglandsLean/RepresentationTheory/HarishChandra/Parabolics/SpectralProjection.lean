import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantProjection
import Mathlib.LinearAlgebra.Projection

/-! # Projection along the nonnegative eigenspaces of an adjoint action -/

noncomputable section

open LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The bracket adds adjoint eigenvalues.

Blueprint: harish_chandra.spectral_projection
-/
theorem adjoint_eigenbracket {H X Y : g} {c d : ℂ}
    (hx : ⁅H,X⁆ = c • X) (hy : ⁅H,Y⁆ = d • Y) :
    ⁅H,⁅X,Y⁆⁆ = (c+d) • ⁅X,Y⁆ := by
  rw [leibniz_lie,hx,hy,smul_lie,lie_smul,add_smul]

private theorem spectral_stability {H X : g} {c : ℂ}
    (hx : ⁅H,X⁆ = c • X) {T : Set ℂ} (ht : ∀ d ∈ T, c+d ∈ T) :
    let U := ⨆ z ∈ T, (ad ℂ g H).eigenspace z
    ∀ Y ∈ U, ⁅X,Y⁆ ∈ U := by
  intro U
  suffices U ≤ U.comap (ad ℂ g X) from fun _ h ↦ this h
  refine iSup₂_le fun d hd Y hY ↦ ?_
  have he : ⁅X,Y⁆ ∈ (ad ℂ g H).eigenspace (c+d) :=
    End.mem_eigenspace_iff.mpr (adjoint_eigenbracket hx (End.mem_eigenspace_iff.mp hY))
  exact (show (ad ℂ g H).eigenspace (c+d) ≤ U from le_iSup₂_of_le (c+d) (ht d hd) le_rfl) he

set_option maxHeartbeats 1800000 in
/-- The coefficient projection of a negative eigenbasis has invariant kernel.
The given coordinate forms need only be dual on the negative subspace.

Blueprint: harish_chandra.spectral_projection
-/
theorem spectral_projection {I : Type*} [Fintype I] [DecidableEq I] (H : g)
    (f : I → g) (r : g →ₗ[ℂ] I → ℂ) (hr : ∀ i j, r (f i) j = if i = j then 1 else 0)
    (hf : ∀ i, ∃ z : ℂ, z.re < 0 ∧ ⁅H,f i⁆ = z • f i)
    (N : Set g) (hn : ∀ X ∈ N, ∃ z : ℂ, 0 < z.re ∧ ⁅H,X⁆ = z • X)
    (Z : Submodule ℂ g) (hz : ∀ X ∈ Z, ⁅H,X⁆ = 0)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range f) ⊔ Z = ⊤) :
    let W := Submodule.span ℂ (Set.range f)
    W = (⨆ z ∈ {z : ℂ | z.re < 0}, (ad ℂ g H).eigenspace z) ∧
    ∃ p : g →ₗ[ℂ] I → ℂ, (∀ i j, p (f i) j = if i = j then 1 else 0) ∧
      (∀ (X : g) (c : ℂ), 0 ≤ c.re → ⁅H,X⁆ = c • X → ∀ Y, p Y = 0 → p ⁅X,Y⁆ = 0) ∧
      ∀ (X : g) (c : ℂ), c.re ≤ 0 → ⁅H,X⁆ = c • X → ∀ Y ∈ W, ⁅X,Y⁆ ∈ W := by
  intro W
  let D := ad ℂ g H
  let T := {z : ℂ | z.re < 0}
  let U := ⨆ z ∈ Tᶜ, D.eigenspace z
  have h₁ : Submodule.span ℂ N ≤ ⨆ z ∈ {z : ℂ | 0 < z.re}, D.eigenspace z := by
    refine Submodule.span_le.mpr fun X h ↦ ?_
    obtain ⟨z,hz,he⟩ := hn X h
    have hl : D.eigenspace z ≤ ⨆ c ∈ {c : ℂ | 0 < c.re}, D.eigenspace c := le_iSup₂_of_le z hz le_rfl
    exact hl (End.mem_eigenspace_iff.mpr he)
  have h₂ : W ≤ ⨆ z ∈ T, D.eigenspace z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨z,hz,he⟩ := hf i
    have hl : D.eigenspace z ≤ ⨆ c ∈ T, D.eigenspace c := le_iSup₂_of_le z hz le_rfl
    exact hl (End.mem_eigenspace_iff.mpr he)
  have h₃ : Z ≤ D.eigenspace 0 := fun X hx ↦ End.mem_eigenspace_iff.mpr
    ((hz X hx).trans (zero_smul ℂ X).symm)
  have hw := (three_signs D _ W Z ht h₁ h₂ h₃).2.1
  have hc : IsCompl W U := by
    refine ⟨(D.eigenspaces_iSupIndep.disjoint_biSup_biSup disjoint_compl_right).mono_left h₂,
      codisjoint_iff.mpr (top_unique ?_)⟩
    rw [← ht]
    have hp : Submodule.span ℂ N ≤ U := h₁.trans (iSup₂_le fun z hz ↦
      le_iSup₂_of_le z (show z ∈ Tᶜ from not_lt.mpr (le_of_lt (show 0 < z.re from hz))) le_rfl)
    have h₀ : Z ≤ U := h₃.trans (le_iSup₂_of_le 0 (show 0 ∈ Tᶜ by simp [T]) le_rfl)
    exact sup_le (sup_le (hp.trans le_sup_right) le_sup_left) (h₀.trans le_sup_right)
  let q := W.projectionOnto U hc
  let p := r.comp (W.subtype.comp q)
  have hk (Y) : p Y = 0 ↔ Y ∈ U := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hc]
    change r (q Y).val = 0 ↔ q Y = 0
    refine ⟨fun he ↦ Subtype.ext ?_,fun he ↦ by rw [he]; exact map_zero r⟩
    have eq := (projected_coordinates hr (q Y).val).2 (q Y).property
    rw [he] at eq
    simpa using eq
  refine ⟨hw,p,?_,?_,?_⟩
  · intro i j
    have h : f i ∈ W := Submodule.subset_span ⟨i,rfl⟩
    have he : q (f i) = ⟨f i,h⟩ := Submodule.projectionOnto_apply_left hc ⟨_,h⟩
    change r (q (f i)).val j = _
    rw [he]
    exact hr i j
  · intro X c h₀ he Y hY
    refine (hk _).mpr (spectral_stability he (T := Tᶜ) ?_ Y ((hk _).mp hY))
    intro d hd
    change ¬ (c+d).re < 0
    rw [Complex.add_re]
    exact not_lt.mpr (add_nonneg h₀ (not_lt.mp hd))
  intro X c h₀ he
  rw [hw]
  refine spectral_stability he ?_
  intro d hd
  change (c+d).re < 0
  rw [Complex.add_re]
  exact add_neg_of_nonpos_of_neg h₀ hd

end Langlands.HarishChandra.Parabolic
