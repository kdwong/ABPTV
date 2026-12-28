import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularSections
import Mathlib.Tactic.Abel

/-! # Symbols on polynomial sections and their scalar values -/

noncomputable section

open Module Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K V} {g : (ℂ → V) →ₗ[ℂ] M}
  {T : End ℂ M} {F : Submodule ℂ M}

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {q : V →ₗ[ℂ] E} {a b : K → ℂ} {x y z : ℂ → V}

/-- Translation of the values of a section.

Blueprint: harish_chandra.section_symbol
-/
def sectionTranslate (ρ : Representation ℂ K V) (k : K) : End ℂ (ℂ → V) where
  toFun := fun x t ↦ ρ k (x t)
  map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
  map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _

/-- The same scalar function acts on compact values at zero and on
the reduction of scalar expressions modulo the parameter.

Blueprint: harish_chandra.section_symbol
-/
structure HasSectionSymbol (ρ : Representation ℂ K V) (q : V →ₗ[ℂ] E)
    (g : (ℂ → V) →ₗ[ℂ] M) (T : End ℂ M) (F : Submodule ℂ M)
    (a : K → ℂ) (x y : ℂ → V) : Prop where
  poly : y ∈ polynomialVectors V
  value : ∀ k, q (ρ k (y 0)) = a k • q (ρ k (x 0))
  leading : ∀ k, g (sectionTranslate ρ k y) - a k • g (sectionTranslate ρ k x) ∈
    (regularSpan T F).map T

namespace HasSectionSymbol

/-- The resulting section is regular on every translate.

Blueprint: harish_chandra.section_symbol
-/
theorem regular (h : HasSectionSymbol ρ q g T F a x y)
    (hx : x ∈ regularSections ρ g (regularSpan T F)) :
    y ∈ regularSections ρ g (regularSpan T F) := by
  refine ⟨h.poly,fun k ↦ ?_⟩
  have hm := (regularSpan T F).add_mem (regularSpan.stable (h.leading k))
    ((regularSpan T F).smul_mem (a k) (show g (sectionTranslate ρ k x) ∈ regularSpan T F
      from hx.2 k))
  rw [sub_add_cancel] at hm
  exact hm

/-- Additive compatibility.

Blueprint: harish_chandra.section_symbol
-/
theorem add (h : HasSectionSymbol ρ q g T F a x y)
    (h' : HasSectionSymbol ρ q g T F b x z) :
    HasSectionSymbol ρ q g T F (a+b) x (y+z) := by
  refine ⟨Submodule.add_mem _ h.poly h'.poly,fun k ↦ ?_,fun k ↦ ?_⟩
  · rw [Pi.add_apply,map_add,map_add,h.value,h'.value,Pi.add_apply,add_smul]
  rw [map_add,map_add,Pi.add_apply,add_smul,add_sub_add_comm]
  exact Submodule.add_mem _ (h.leading k) (h'.leading k)

/-- Scalar compatibility.

Blueprint: harish_chandra.section_symbol
-/
theorem smul (h : HasSectionSymbol ρ q g T F a x y) (c : ℂ) :
    HasSectionSymbol ρ q g T F (c • a) x (c • y) := by
  refine ⟨Submodule.smul_mem _ c h.poly,fun k ↦ ?_,fun k ↦ ?_⟩
  · rw [Pi.smul_apply,map_smul,map_smul,h.value,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sub]
  exact Submodule.smul_mem _ c (h.leading k)

/-- A constant function has a constant scalar lift.

Blueprint: harish_chandra.section_symbol
-/
theorem constant (c : ℂ) (hx : x ∈ polynomialVectors V) :
    HasSectionSymbol ρ q g T F (fun _ ↦ c) x (c • x) := by
  refine ⟨Submodule.smul_mem _ c hx,fun k ↦ ?_,fun k ↦ ?_⟩
  · rw [Pi.smul_apply,map_smul,map_smul]
  rw [map_smul,map_smul,sub_self]
  exact Submodule.zero_mem _

/-- Two successive symbols multiply.

Blueprint: harish_chandra.section_symbol
-/
theorem mul (h : HasSectionSymbol ρ q g T F a y z)
    (h' : HasSectionSymbol ρ q g T F b x y) :
    HasSectionSymbol ρ q g T F (a*b) x z := by
  refine ⟨h.poly,fun k ↦ ?_,fun k ↦ ?_⟩
  · rw [h.value,h'.value,Pi.mul_apply,mul_smul]
  have hh := ((regularSpan T F).map T).add_mem (h.leading k)
    (Submodule.smul_mem _ (a k) (h'.leading k))
  rw [smul_sub,sub_add_sub_cancel,← mul_smul] at hh
  exact hh

end HasSectionSymbol

end Langlands.HarishChandra
