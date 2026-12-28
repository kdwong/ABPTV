import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularDegrees
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial

/-! # Annihilators from a triangular grading -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u V : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ End ℂ V)
  (W : Submodule ℂ V) (i : u →ₗ⁅ℂ⁆ g) (D : End ℂ V)

set_option quotPrecheck false
local notation "Z₀" => (⨆ c : ℂ, ⨆ (_ : c ≠ 0), D.eigenspace c)

/-- The zero eigenspace injects into the quotient by the sum of the
other eigenspaces, including for an infinite-dimensional ambient space.

Blueprint: harish_chandra.triangular_polynomial
-/
theorem polynomial_modulo (T : End ℂ V) (v : V) (hv : D v = 0)
    (ht : ∀ w, D (T w) = T (D w)) (F : Submodule ℂ V) [Module.Finite ℂ F]
    (h : ∀ p : Polynomial ℂ, aeval T p v ∈ F ⊔ Z₀) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval T p v = 0 := by
  let e : Polynomial ℂ →ₗ[ℂ] V :=
    { toFun := fun p ↦ aeval T p v
      map_add' := fun p q ↦ LinearMap.congr_fun (map_add (aeval T) p q) v
      map_smul' := fun c p ↦ LinearMap.congr_fun (map_smul (aeval T) c p) v }
  let q := (Z₀).mkQ
  have hq (p) : (q.comp e) p ∈ F.map q := by
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (h p)
    refine ⟨x,hx,?_⟩
    change q x = q (aeval T p v)
    rw [← he,map_add,show q y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy,add_zero]
  let f := (q.comp e).codRestrict (F.map q) hq
  have hh : ¬ Function.Injective f := fun hi ↦
    Polynomial.not_finite (Module.Finite.of_injective f hi)
  rw [injective_iff_map_eq_zero] at hh
  push Not at hh
  obtain ⟨p,hp,h₀⟩ := hh
  have hz : aeval T p v ∈ Z₀ :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hp)
  refine ⟨p,h₀,Submodule.disjoint_def.mp (D.eigenspaces_iSupIndep 0) _ ?_ hz⟩
  rw [End.mem_eigenspace_iff,Jacquet.polynomial_intertwine ht,hv,map_zero,zero_smul]

/-- Any commuting grading element acts locally finitely on the initial
space of a triangular filtration satisfying the degree condition.

Blueprint: harish_chandra.triangular_polynomial
-/
theorem triangular_polynomial [Module.Finite ℂ g] [Module.Finite ℂ W] (hw : ∀ v ∈ W, D v = 0)
    (hg : ∀ X : g, X ∈ Submodule.span ℂ {Y | W ≤ W.comap (σ Y) ∨
      ∃ c : ℂ, c.re ≤ 0 ∧ ∀ v, D (σ Y v) - σ Y (D v) = c • σ Y v})
    (hu : ∀ X, i X ∈ Submodule.span ℂ {Y | ∃ c : ℂ, c.re < 0 ∧
      ∀ v, D (σ Y v) - σ Y (D v) = c • σ Y v})
    {N : ℕ} (hN : filtration σ W N ≤ lower σ W i N)
    (H : g) (hh : ∀ v, D (σ H v) = σ H (D v)) (v : V) (hv : v ∈ W) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ aeval (σ H) p v = 0 := by
  have := filtration_finite σ W N
  let F := ⨆ n, filtration σ W n
  have hf : F ≤ filtration σ W N ⊔ Z₀ :=
    iSup_le fun n ↦ (triangular_degrees σ W i D hw hg hu hN n).2
  have ht : F ≤ F.comap (σ H) :=
    iSup_le fun n ↦ fun _ hx ↦ le_iSup (filtration σ W) (n+1) (act_mem σ W H hx)
  exact polynomial_modulo D (σ H) v (hw _ hv) hh (filtration σ W N)
    fun p ↦ hf (Jacquet.polynomial_mem (A := σ H) (S := F) (fun _ hx ↦ ht hx) p v
      (le_iSup (filtration σ W) 0 hv))

end Langlands.HarishChandra.Osborne
