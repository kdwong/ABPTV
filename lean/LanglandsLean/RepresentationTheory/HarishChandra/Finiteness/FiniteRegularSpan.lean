import LanglandsLean.RepresentationTheory.HarishChandra.Families.RegularSpan
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # Finite systems inside a regular span -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {T : End ℂ M} {F : Submodule ℂ M}

namespace regularSpan

set_option maxHeartbeats 500000 in
/-- A single finite system covers any finite-dimensional family of expressions.

Blueprint: harish_chandra.finite_regular_span
-/
theorem finite_cover {N : Type*} [AddCommGroup N] [Module ℂ N]
    (L : M →ₗ[ℂ] N) {A B : Submodule ℂ N} [Module.Finite ℂ A]
    (h : A ≤ (regularSpan T F).map L ⊔ B) :
    ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ W ≤ F ⊔ W.map T ∧ A ≤ W.map L ⊔ B := by
  obtain ⟨S,hS,he⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp
    (inferInstance : Module.Finite ℂ A))
  have := hS.to_subtype
  have hx (x : S) : ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ W ≤ F ⊔ W.map T ∧
      x.val ∈ W.map L ⊔ B := by
    obtain ⟨_,⟨v,hv,rfl⟩,w,hw,heq⟩ := Submodule.mem_sup.mp
      (h (show x.val ∈ A from he ▸ Submodule.subset_span x.property))
    obtain ⟨W,hW,hv,h₁⟩ := mem.mp hv
    exact ⟨W,hW,h₁,Submodule.mem_sup.mpr ⟨_,Submodule.mem_map_of_mem hv,w,hw,heq⟩⟩
  choose W hW h₁ h₂ using hx
  refine ⟨⨆ x : S, W x,inferInstance,iSup_le (fun x ↦
    (h₁ x).trans (sup_le_sup le_rfl (Submodule.map_mono (le_iSup W x)))),?_⟩
  rw [← he]
  exact Submodule.span_le.mpr fun x hx ↦
    (sup_le_sup (Submodule.map_mono (le_iSup W ⟨x,hx⟩)) (le_refl B)) (h₂ _)

/-- A finite system may be solved once the inhomogeneous terms are regular.

Blueprint: harish_chandra.finite_regular_span
-/
theorem absorb {A : Submodule ℂ M} [Module.Finite ℂ A]
    (h : A ≤ regularSpan T F ⊔ A.map T) : A ≤ regularSpan T F := by
  obtain ⟨W,hW,hw,hA⟩ := finite_cover (T := T) (F := F) (LinearMap.id : End ℂ M)
    (A := A) (B := A.map T) (by rw [Submodule.map_id]; exact h)
  rw [Submodule.map_id] at hA
  have he : W ≤ F ⊔ (W ⊔ A).map T := hw.trans
    (sup_le_sup (le_refl F) (Submodule.map_mono le_sup_left))
  have hh : A.map T ≤ F ⊔ (W ⊔ A).map T :=
    (Submodule.map_mono le_sup_right).trans le_sup_right
  exact fun x hx ↦ ⟨W ⊔ A,inferInstance,Submodule.mem_sup_right hx,
    sup_le he (hA.trans (sup_le he hh))⟩

/-- If reduction vanishes on all generators, they lie in a finite invariant space.

Blueprint: harish_chandra.finite_regular_span
-/
theorem reduction [Module.Finite ℂ F] (h : F ≤ (regularSpan T F).map T) :
    ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ F ≤ W ∧ W.map T ≤ W := by
  obtain ⟨W,hW,hw,hF⟩ := finite_cover (T := T) (F := F) T (A := F) (B := ⊥)
    (h.trans le_sup_left)
  rw [sup_bot_eq] at hF
  have he := Submodule.eq_of_le_of_finrank_le (hw.trans (sup_le hF le_rfl))
    (Submodule.finrank_map_le T W)
  exact ⟨W,hW,hF.trans he.ge,he.ge⟩

/-- Vanishing reduction implies polynomial torsion of each individual value.

Blueprint: harish_chandra.finite_regular_span
-/
theorem reduction_value [Module.Finite ℂ F] (h : F ≤ (regularSpan T F).map T)
    {x : M} (hx : x ∈ regularSpan T F) :
    ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ x ∈ W ∧ W.map T ≤ W := by
  obtain ⟨W,hW,hw,hF⟩ := finite_cover (T := T) (F := F) T (A := F) (B := ⊥)
    (h.trans le_sup_left)
  rw [sup_bot_eq] at hF
  obtain ⟨B,hB,hx,hb⟩ := mem.mp hx
  have he : W ⊔ B ≤ (W ⊔ B).map T :=
    (sup_closed hw hb).trans (sup_le (hF.trans (Submodule.map_mono le_sup_left)) le_rfl)
  have heq := Submodule.eq_of_le_of_finrank_le he (Submodule.finrank_map_le T _)
  exact ⟨W ⊔ B,inferInstance,Submodule.mem_sup_right hx,heq.ge⟩

end regularSpan

end Langlands.HarishChandra
