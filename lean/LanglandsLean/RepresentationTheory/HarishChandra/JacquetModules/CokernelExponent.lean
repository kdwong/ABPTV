import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBruhat

/-! # The ordinary evaluation term disappears in a quotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {X V E Z : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Z] [Module ℂ Z]

/-- A nonzero weight in the dual of the quotient must occur below
the initial evaluation term.

Blueprint: harish_chandra.cokernel_exponent
-/
theorem cokernel_exponent (T : X →ₗ[ℂ] V) (q : V →ₗ[ℂ] Z) (e : V →ₗ[ℂ] E)
    (hq : Function.Surjective q) (hT : ∀ x, q (T x) = 0) (he : Function.Surjective (e.comp T))
    {A : End ℂ V} {N : Set (End ℂ V)} {b : ℝ}
    (ha : ∀ v ∈ LinearMap.ker e, A v ∈ LinearMap.ker e)
    (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ) (hF : torsion N ≤ F s)
    (h₀ : ∀ f ∈ F 0, ∀ v ∈ LinearMap.ker e, f v = 0)
    (hs : ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < b ∧
      ∃ m : ℕ, ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i})
    {η : ℂ} {g : Dual ℂ Z} (hg : g ≠ 0) (ht : g.comp q ∈ torsion N)
    (hw : ∀ v, (g.comp q) (A v) = -η • (g.comp q) v) :
    η.re < b := by
  by_contra! h
  have hs' := testSpace_filtration (χ := -η) ha F s h₀ (fun i hi ↦
    (hs i hi).trans <| Submodule.span_mono <| by
      rintro f ⟨μ,hm,hf⟩
      exact ⟨μ,by rw [Complex.neg_re, neg_neg]; exact hm.trans_le h,hf⟩)
  obtain ⟨p,hp,hu⟩ := hs' (hF ht)
  have hn : p.eval (-η) ≠ 0 := by simpa using hp 0 le_rfl
  apply hg
  ext z
  obtain ⟨v,rfl⟩ := hq z
  obtain ⟨x,hx⟩ := he (e v)
  have hne := hu (v - T x)
    (LinearMap.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact hx.symm))
  rw [polynomial_weight hw] at hne
  have hz := (smul_eq_zero.mp hne).resolve_left hn
  rwa [LinearMap.comp_apply, map_sub, hT, sub_zero] at hz

end Langlands.HarishChandra.Jacquet
