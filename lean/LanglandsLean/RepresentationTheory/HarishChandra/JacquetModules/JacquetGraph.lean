import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ArtinRees
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Restriction of the extremal weight to a graph -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D E u : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {R : Submodule ℂ (D × D)} {A : End ℂ D} {q : D →ₗ[ℂ] E}
  {χ : ℂ} {Z : Submodule ℂ E}

private theorem graph_polynomial (h : ∀ v w, (v,w) ∈ R → (A v,A w) ∈ R)
    (p : Polynomial ℂ) {x y : D} (he : (x,y) ∈ R) :
    (aeval A p x, aeval A p y) ∈ R := by
  let T := A.prodMap A
  have ht : ∀ v ∈ R, T v ∈ R := fun v ↦ h v.1 v.2
  have h₁ := polynomial_intertwine (A := T) (B := A) (T := LinearMap.fst ℂ D D)
    (fun _ ↦ rfl) p (x,y)
  have h₂ := polynomial_intertwine (A := T) (B := A) (T := LinearMap.snd ℂ D D)
    (fun _ ↦ rfl) p (x,y)
  change (aeval T p (x,y)).1 = aeval A p x at h₁
  change (aeval T p (x,y)).2 = aeval A p y at h₂
  rw [← h₁, ← h₂]
  exact polynomial_mem ht p _ he

set_option maxHeartbeats 650000 in
/-- An extremal evaluation controls every morphism on a submodule
after passing to a quotient on which the minimal nilradical acts trivially.

Blueprint: harish_chandra.jacquet_graph
-/
theorem graph_weight (σ : u →ₗ⁅ℂ⁆ End ℂ D) (hg : IsFinitelyGeneratedLieAction σ)
    (hq : ∀ v, q (A v) = χ • q v) (hz : ∀ X v, q (σ X v) ∈ Z)
    (b : ℕ → Polynomial ℂ) (hb : ∀ n, (b n).eval χ = 1)
    (hk : ∀ n v, q v = 0 → aeval A (b n) v ∈ power (Set.range σ) n)
    (ha : ∀ v w, (v,w) ∈ R → (A v,A w) ∈ R)
    (hu : ∀ X v w, (v,w) ∈ R → (σ X v,σ X w) ∈ R)
    (hi : ∀ y, (0,y) ∈ R → y = 0)
    {x y : D} (he : (x,y) ∈ R) (hx : q x = 0) : q y ∈ Z := by
  let W (n : ℕ) : Submodule ℂ D :=
    { carrier := {v | ∃ w, (v,w) ∈ R ∧ (0 < n → q w ∈ Z)}
      zero_mem' := ⟨0,R.zero_mem,fun _ ↦ by rw [map_zero]; exact Z.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨w,hw,hw'⟩ ⟨z,hz,hz'⟩
        exact ⟨w+z,R.add_mem hw hz,fun h ↦ by rw [map_add]; exact Z.add_mem (hw' h) (hz' h)⟩
      smul_mem' := by
        rintro c _ ⟨w,hw,hw'⟩
        exact ⟨c • w,R.smul_mem c hw,fun h ↦ by rw [map_smul]; exact Z.smul_mem c (hw' h)⟩ }
  have hw : Antitone W := by
    rintro m n hmn v ⟨w,hw,h⟩
    exact ⟨w,hw,fun h' ↦ h (h'.trans_le hmn)⟩
  have hs (n X) : W n ≤ (W (n+1)).comap (σ X) := by
    rintro v ⟨w,hw,_⟩
    exact ⟨σ X w,hu X v w hw,fun _ ↦ hz X w⟩
  obtain ⟨S,hS,hg'⟩ := (lie_generation_iff σ).mp hg
  obtain ⟨c,hc⟩ := artin_rees W σ hS hg' hw hs
  have h' := graph_polynomial ha (b (1+c)) he
  have h₀ : aeval A (b (1+c)) x ∈ W 0 := ⟨_,h',fun h ↦ (lt_irrefl _ h).elim⟩
  obtain ⟨w,hw,hw'⟩ := hc 1 (show aeval A (b (1+c)) x ∈ W 0 ⊓
    power (Set.range σ) (1+c) from ⟨h₀,hk _ x hx⟩)
  have hl : (0, aeval A (b (1+c)) y - w) ∈ R := by
    simpa only [Prod.mk_sub_mk, sub_self] using R.sub_mem h' hw
  have hy := hw' Nat.zero_lt_one
  rwa [← sub_eq_zero.mp (hi _ hl), polynomial_weight hq, hb, one_smul] at hy

end Langlands.HarishChandra.Jacquet
