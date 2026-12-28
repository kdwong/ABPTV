import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBruhat
import Mathlib.RepresentationTheory.Intertwining

/-! # Eigenforms on ordinary coinvariants -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ Γ V) (N : Set Γ) (a : Γ) (χ : ℂ)

/-- Ordinary eigenforms for the transpose of the grading element.

Blueprint: harish_chandra.jacquet_eigenforms
-/
def eigenforms : Submodule ℂ (Dual ℂ V) where
  carrier := {f | (∀ n ∈ N, ∀ v, f (π n v) = 0) ∧ ∀ v, f (π a v) = χ • f v}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ ↦ (smul_zero _).symm⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun n hn v ↦ by simp only [LinearMap.add_apply, hf n hn, hg n hn, zero_add],
      fun v ↦ by simp only [LinearMap.add_apply, hf', hg', smul_add]⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨fun n hn v ↦ by simp only [LinearMap.smul_apply, hf n hn, smul_zero],
      fun v ↦ by rw [LinearMap.smul_apply, hf', smul_comm, LinearMap.smul_apply]⟩

variable {π N a χ}

/-- The equations on the nilradical and the grading element.

Blueprint: harish_chandra.jacquet_eigenforms
-/
theorem mem_eigenforms {f : Dual ℂ V} : f ∈ eigenforms π N a χ ↔
    (∀ n ∈ N, ∀ v, f (π n v) = 0) ∧ ∀ v, f (π a v) = χ • f v := Iff.rfl

/-- An ordinary eigenform has torsion order at most one.

Blueprint: harish_chandra.jacquet_eigenforms
-/
theorem eigenforms_torsion : eigenforms π N a χ ≤ torsion (π '' N) := by
  intro f hf
  have h : power (π '' N) 1 ≤ LinearMap.ker f := by
    apply power_le
    rintro _ ⟨n,hn,rfl⟩ v _
    exact (mem_eigenforms.mp hf).1 n hn v
  exact ⟨1, fun _ hv ↦ h hv⟩

/-- Strictly smaller contragredient exponents exclude the eigenform.

Blueprint: harish_chandra.jacquet_eigenforms
-/
theorem eigenforms_zero (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ)
    (hF : torsion (π '' N) ≤ F s) (h₀ : F 0 = ⊥)
    (hstep : ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < -χ.re ∧
      ∃ m : ℕ, ((-(π a).dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i}) :
    eigenforms π N a χ = ⊥ := by
  apply bot_unique
  intro f hf
  have ht := testSpace_filtration (A := π a) (χ := χ) (U := ⊤)
    (fun _ _ ↦ Submodule.mem_top) F s
    (fun g hg v _ ↦ by rw [h₀, Submodule.mem_bot] at hg; rw [hg]; rfl) hstep
  obtain ⟨b,hb,hg⟩ := ht (hF (eigenforms_torsion hf))
  have hn : b.eval χ ≠ 0 := by simpa using hb 0 le_rfl
  rw [Submodule.mem_bot]
  ext v
  have he := hg v Submodule.mem_top
  rw [polynomial_weight (mem_eigenforms.mp hf).2] at he
  exact (smul_eq_zero.mp he).resolve_left hn

end Langlands.HarishChandra.Jacquet
