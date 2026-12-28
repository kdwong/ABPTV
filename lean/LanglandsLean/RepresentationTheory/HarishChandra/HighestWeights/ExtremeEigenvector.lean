import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # An eigenvector of least real weight -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A single eigenvector killed by all lowering operators.

Blueprint: harish_chandra.extreme_eigenvector
-/
theorem extreme_eigenvector (D : End ℂ V) (W : Submodule ℂ V) [Module.Finite ℂ W]
    (hn : ∃ v ∈ W, v ≠ 0) (hs : ∀ v ∈ W, D v ∈ W) :
    ∃ (v : V) (z : ℂ), v ∈ W ∧ v ≠ 0 ∧ D v = z • v ∧
      ∀ (T : End ℂ V) (c : ℂ), 0 < c.re → (∀ w ∈ W, T w ∈ W) →
        (∀ w, T (D w) - D (T w) = c • T w) → T v = 0 := by
  obtain ⟨v,hv,h₀⟩ := hn
  have : Nontrivial W := ⟨⟨⟨v,hv⟩,0,fun e ↦ h₀ (congrArg Subtype.val e)⟩⟩
  let B : End ℂ W := D.restrict hs
  have he : {z : ℂ | B.HasEigenvalue z}.Nonempty := End.exists_eigenvalue B
  obtain ⟨z,hz,hm⟩ := Set.exists_min_image _ Complex.re (End.finite_hasEigenvalue B) he
  obtain ⟨x,hx,hx'⟩ := (show B.HasEigenvalue z from hz).exists_hasEigenvector
  have h : D x.val = z • x.val := congrArg Subtype.val (End.mem_eigenspace_iff.mp hx)
  refine ⟨x.val,z,x.property,fun e ↦ hx' (Subtype.ext e),h,?_⟩
  intro T c hc ht hd
  by_contra hn
  let y : W := ⟨T x.val,ht _ x.property⟩
  have hy : B.HasEigenvalue (z-c) := by
    refine End.hasEigenvalue_of_hasEigenvector (x := y) ⟨End.mem_eigenspace_iff.mpr
      (Subtype.ext ?_),fun e ↦ hn (congrArg Subtype.val e)⟩
    change D (T x.val) = (z-c) • T x.val
    rw [← sub_sub_cancel (T (D x.val)) (D (T x.val)),hd,h,map_smul,sub_smul]
  exact (not_lt_of_ge (hm (z-c) hy)) (by rw [Complex.sub_re]; exact sub_lt_self _ hc)

end Langlands.HarishChandra.Osborne
