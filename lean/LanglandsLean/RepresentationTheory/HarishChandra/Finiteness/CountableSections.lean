import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Countable spanning sets of regular sections -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  (G : ComplexAffineGroup K)

/-- A countable spanning set of the coordinate ring.

Blueprint: harish_chandra.countable_sections
-/
theorem countable_coordinates :
    ∃ S : Set G.Coord, S.Countable ∧ Submodule.span ℂ S = ⊤ := by
  classical
  obtain ⟨s,hs⟩ := G.finiteType.out
  let f := fun w : List ↥s ↦ (w.map Subtype.val).prod
  refine ⟨Set.range f,Set.countable_range f,top_unique ?_⟩
  have he : Submodule.span ℂ (Submonoid.closure (s : Set G.Coord) : Set G.Coord) = ⊤ := by
    rw [← Algebra.adjoin_eq_span,hs]
    rfl
  rw [← he]
  apply Submodule.span_mono
  intro x hx
  change x ∈ Submonoid.closure (s : Set G.Coord) at hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩],by simp [f]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u ++ v,by simp [f]⟩

/-- Every regular section with values in a finite-dimensional subspace
is a finite sum of products of scalar coordinates and inducing vectors.

Blueprint: harish_chandra.countable_sections
-/
theorem countable_sections (hE : ∃ S : Set E, S.Countable ∧ Submodule.span ℂ S = ⊤) :
    ∃ T : Set (K → E), T.Countable ∧ ∀ f : K → E,
      (∃ U : Submodule ℂ E, Module.Finite ℂ U ∧ ∀ k, f k ∈ U) →
      (∀ l : Dual ℂ E, G.Regular (fun k ↦ l (f k))) → f ∈ Submodule.span ℂ T := by
  obtain ⟨S,hS,hs⟩ := countable_coordinates G
  obtain ⟨B,hB,hb⟩ := hE
  let F (a : G.Coord) (v : E) : K → E := fun k ↦ G.point k a • v
  let T := (fun p : G.Coord × E ↦ F p.1 p.2) '' (S ×ˢ B)
  let W := Submodule.span ℂ T
  have F₁ (a : G.Coord) (ha : a ∈ S) (v : E) : F a v ∈ W := by
    have hv : v ∈ Submodule.span ℂ B := hb.symm ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨(a,y),⟨ha,hy⟩,rfl⟩
    | zero => simp only [F,smul_zero]; exact W.zero_mem
    | add x y _ _ hx hy =>
      rw [show F a (x+y) = F a x + F a y from funext fun k ↦ smul_add _ _ _]
      exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [show F a (c • x) = c • F a x from funext fun k ↦ smul_comm _ _ _]
      exact W.smul_mem c hx
  have F₂ (a : G.Coord) (v : E) : F a v ∈ W := by
    have ha : a ∈ Submodule.span ℂ S := hs.symm ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha => exact F₁ a ha v
    | zero => simp only [F,map_zero,zero_smul]; exact W.zero_mem
    | add a b _ _ ha hb =>
      rw [show F (a+b) v = F a v + F b v from funext fun k ↦ by simp [F,add_smul]]
      exact W.add_mem ha hb
    | smul c a _ ha =>
      rw [show F (c • a) v = c • F a v from funext fun k ↦ by simp [F,smul_smul]]
      exact W.smul_mem c ha
  refine ⟨T,(hS.prod hB).image _,fun f hf hr ↦ ?_⟩
  obtain ⟨n,e,l,he,_⟩ := finite_expansion f hf 0
  choose a ha using fun i ↦ hr (l i)
  have heq : f = ∑ i, F (a i) (e i) := by
    ext k
    rw [Finset.sum_apply]
    simpa only [F,ha] using he k
  rw [heq]
  exact W.sum_mem fun i _ ↦ F₂ _ _

end Langlands.HarishChandra
