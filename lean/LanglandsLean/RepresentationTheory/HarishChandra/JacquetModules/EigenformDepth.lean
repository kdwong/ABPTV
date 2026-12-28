import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.UniformIntersection
import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ArtinRees
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # A uniform depth for ordinary eigenforms on all submodules -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {A : End ℂ V} {N : Set (End ℂ V)} {S : Finset ℝ}

set_option maxHeartbeats 620000 in
/-- An eigenform of bounded real exponent on a submodule vanishes on
the intersection with a fixed power of the ambient nilradical.

Blueprint: harish_chandra.eigenform_depth
-/
theorem eigenform_depth (σ : u →ₗ⁅ℂ⁆ End ℂ V) (hg : IsFinitelyGeneratedLieAction σ)
    (hn : Submodule.span ℂ (Set.range σ) = Submodule.span ℂ N)
    (hN : ∀ Y ∈ N, ∃ t ∈ S, ∀ v, A (Y v) - Y (A v) = (t : ℂ) • Y v)
    {ε b : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε)
    {p : Polynomial ℂ} (ha : ∀ v, aeval A p v ∈ power N 1)
    (hp : ∀ z : ℂ, z.re < b → p.eval z ≠ 0)
    (U : Submodule ℂ V) (hu : ∀ v ∈ U, A v ∈ U)
    (hσ : ∀ Y, U ≤ U.comap (σ Y)) (f : Dual ℂ V)
    (hf : ∀ Y, ∀ v ∈ U, f (σ Y v) = 0) {η : ℂ} (hη : ∀ v ∈ U, f (A v) = η • f v)
    {d : ℕ} (hd : η.re < b + d * ε) : ∀ v ∈ U, v ∈ power N d → f v = 0 := by
  let L := U ⊓ LinearMap.ker f
  let W := fun n : ℕ ↦ if n = 0 then U else L
  have hw : Antitone W := antitone_nat_of_succ_le fun n ↦ by
    unfold W
    rw [if_neg (Nat.succ_ne_zero _)]
    split
    · exact inf_le_left
    exact le_rfl
  have hi (n : ℕ) (Y : u) : W n ≤ (W (n+1)).comap (σ Y) := by
    intro v hv
    have hx : v ∈ U := (show W n ≤ U from (hw (Nat.zero_le n)).trans (by simp [W])) hv
    rw [show W (n+1) = L from if_neg (Nat.succ_ne_zero _)]
    exact ⟨hσ Y hx,hf Y v hx⟩
  obtain ⟨s,hs,hs'⟩ := (lie_generation_iff σ).mp hg
  obtain ⟨c,hc⟩ := artin_rees W σ hs hs' hw hi
  have hr : ∃ m, U ⊓ power N m ≤ L := by
    refine ⟨1+c,?_⟩
    simpa only [W,if_pos rfl,if_neg one_ne_zero,power_eq_of_span hn] using hc 1
  have hl (v : V) (hv : v ∈ L) : A v ∈ L := by
    refine ⟨hu v hv.1,?_⟩
    change f (A v) = 0
    rw [hη v hv.1,show f v = 0 from hv.2,smul_zero]
  have hq (v : V) (hv : v ∈ U) : aeval A (X - C η) v ∈ L := by
    refine ⟨polynomial_mem hu _ v hv,?_⟩
    change f (aeval A (X - C η) v) = 0
    rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,LinearMap.sub_apply,
      LinearMap.smul_apply,End.one_apply,map_sub,map_smul,hη v hv,sub_self]
  have hq' (z : ℂ) (hz : η.re < z.re) : (X - C η).eval z ≠ 0 := by
    rw [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun h ↦ hz.ne (congrArg Complex.re h.symm)
  have h := uniform_intersection hN hS he ha hp hu hl hq hq' hr hd
  exact fun _ hv hx ↦ (h ⟨hv,hx⟩).2

end Langlands.HarishChandra.Jacquet
