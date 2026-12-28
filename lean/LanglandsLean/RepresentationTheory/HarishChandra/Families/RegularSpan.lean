import LanglandsLean.RepresentationTheory.HarishChandra.Families.ParameterLine

/-! # Linear systems with constant term the identity -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  {T : End ℂ M} {F : Submodule ℂ M}

/-- Closure of the defining condition under sums.

Blueprint: harish_chandra.regular_span
-/
theorem regularSpan.sup_closed {U W : Submodule ℂ M}
    (hU : U ≤ F ⊔ U.map T) (hW : W ≤ F ⊔ W.map T) :
    U ⊔ W ≤ F ⊔ (U ⊔ W).map T :=
  sup_le (hU.trans (sup_le_sup (le_refl F) (Submodule.map_mono le_sup_left)))
    (hW.trans (sup_le_sup (le_refl F) (Submodule.map_mono le_sup_right)))

/-- Elements obtained by solving finite linear systems with constant term the identity.

Blueprint: harish_chandra.regular_span
-/
def regularSpan (T : End ℂ M) (F : Submodule ℂ M) : Submodule ℂ M where
  carrier := {x | ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ x ∈ W ∧ W ≤ F ⊔ W.map T}
  zero_mem' := ⟨⊥,inferInstance,Submodule.zero_mem _,bot_le⟩
  add_mem' := by
    rintro x y ⟨U,hU,hx,he⟩ ⟨W,hW,hy,hf⟩
    exact ⟨U ⊔ W,inferInstance,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩,regularSpan.sup_closed he hf⟩
  smul_mem' := by
    rintro c x ⟨W,hW,hx,he⟩
    exact ⟨W,hW,W.smul_mem c hx,he⟩

namespace regularSpan

/-- One finite-dimensional subspace suffices for a given vector.

Blueprint: harish_chandra.regular_span
-/
theorem mem {x : M} :
    x ∈ regularSpan T F ↔
      ∃ W : Submodule ℂ M, Module.Finite ℂ W ∧ x ∈ W ∧ W ≤ F ⊔ W.map T := Iff.rfl

/-- Every vector in the initial space has a constant expression.

Blueprint: harish_chandra.regular_span
-/
theorem le : F ≤ regularSpan T F := by
  intro x hx
  exact ⟨Submodule.span ℂ {x},inferInstance,Submodule.subset_span (Set.mem_singleton x),
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)).trans le_sup_left⟩

/-- Multiplication by the parameter preserves the space.

Blueprint: harish_chandra.regular_span
-/
theorem stable : (regularSpan T F).map T ≤ regularSpan T F := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨W,hw,hx,h⟩ := mem.mp hx
  have h₁ : W.map T ≤ (W ⊔ W.map T).map T := Submodule.map_mono le_sup_left
  exact ⟨W ⊔ W.map T,inferInstance,Submodule.mem_sup_right (Submodule.mem_map_of_mem hx),
    sup_le (h.trans (sup_le_sup (le_refl F) h₁)) (h₁.trans le_sup_right)⟩

end regularSpan

end Langlands.HarishChandra
