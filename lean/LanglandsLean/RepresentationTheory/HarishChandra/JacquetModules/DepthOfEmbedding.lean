import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.UniformIntersection
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ArtinRees
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # A depth uniform in the ambient module -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}
  {A : End ℂ V} {B : End ℂ W}

set_option maxHeartbeats 710000 in
/-- Artin-Rees followed by descent from an arbitrary depth to the prescribed one.

Blueprint: harish_chandra.depth_of_embedding
-/
theorem depth_of_embedding [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
    (hg : IsFinitelyGeneratedLieAction δ) (i : V →ₗ[ℂ] W) (hi : Function.Injective i)
    (hσ : ∀ Y v, i (σ Y v) = δ Y (i v)) (hA : ∀ v, i (A v) = B (i v))
    {N : Set (End ℂ W)} (hn : Submodule.span ℂ (Set.range δ) = Submodule.span ℂ N)
    {S : Finset ℝ} (hN : ∀ Y ∈ N, ∃ t ∈ S, ∀ v, B (Y v) - Y (B v) = (t : ℂ) • Y v)
    {ε b c : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε)
    {p : Polynomial ℂ} (ha : ∀ v, aeval B p v ∈ power (Set.range δ) 1)
    (hp : ∀ z : ℂ, z.re < b → p.eval z ≠ 0)
    {j : ℕ} (hl : ∀ v ∈ power (Set.range σ) j, A v ∈ power (Set.range σ) j)
    {q : Polynomial ℂ} (hq : ∀ v, aeval A q v ∈ power (Set.range σ) j)
    (hc : ∀ z : ℂ, c < z.re → q.eval z ≠ 0)
    {d : ℕ} (hd : c < b + d * ε) (x : V) (hx : i x ∈ power (Set.range δ) d) :
    x ∈ power (Set.range σ) j := by
  let F := fun r ↦ (power (Set.range σ) r).map i
  have hf : Antitone F := fun _ _ hr ↦ Submodule.map_mono (antitone _ hr)
  have hs (r) (Y : u) : F r ≤ (F (r+1)).comap (δ Y) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,apply_mem (Set.mem_range_self Y) hv,hσ Y v⟩
  obtain ⟨s,hs₀,hg₀⟩ := (lie_generation_iff δ).mp hg
  obtain ⟨n,hr⟩ := artin_rees F δ hs₀ hg₀ hf hs
  have hh : ∃ m, F 0 ⊓ power N m ≤ F j := by
    refine ⟨j+n,?_⟩
    rw [← power_eq_of_span hn]
    exact hr j
  have h₀ (v) : i v ∈ F 0 := ⟨v,by rw [power]; trivial,rfl⟩
  have hu (v) (hv : v ∈ F 0) : B v ∈ F 0 := by
    obtain ⟨w,_,rfl⟩ := hv
    rw [← hA]
    exact h₀ _
  have hL (v) (hv : v ∈ F j) : B v ∈ F j := by
    obtain ⟨w,hw,rfl⟩ := hv
    exact ⟨_,hl w hw,hA w⟩
  have hq' (v) (hv : v ∈ F 0) : aeval B q v ∈ F j := by
    obtain ⟨w,_,rfl⟩ := hv
    exact ⟨_,hq w,polynomial_intertwine hA q w⟩
  rw [power_eq_of_span hn] at hx ha
  obtain ⟨y,hy,hy'⟩ := uniform_intersection hN hS he ha hp hu hL hq' hc hh hd
    (show i x ∈ F 0 ⊓ power N d from ⟨h₀ x,hx⟩)
  exact hi hy' ▸ hy

end Langlands.HarishChandra.Jacquet
