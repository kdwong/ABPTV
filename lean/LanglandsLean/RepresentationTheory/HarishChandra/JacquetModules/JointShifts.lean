import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointQuotientWeight
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants

/-! # Simultaneous root shifts for relative ordinary weights -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V I R : Type*} [AddCommGroup V] [Module ℂ V]
  (A : I → End ℂ V) (T : R → End ℂ V) (α : R → I → ℂ)
  (hα : ∀ i y v, A y (T i v) - T i (A y v) = α i y • T i v)

include hα

/-- Precomposition with a homogeneous operator subtracts its weight.

Blueprint: harish_chandra.joint_shifts
-/
theorem joint_shifts (d : ℕ) (f : Dual ℂ V) (μ : I → ℂ)
    (hf : f ≠ 0) (hd : ∀ v ∈ power (Set.range T) d, f v = 0)
    (he : ∀ i v, f (A i v) = μ i • f v) :
    ∃ (l : List R) (g : Dual ℂ V), g ≠ 0 ∧ (∀ i v, g (T i v) = 0) ∧
      ∀ y v, g (A y v) = (μ y - (l.map α).sum y) • g v := by
  induction d generalizing f μ with
  | zero =>
    rw [power] at hd
    exact (hf (LinearMap.ext fun v ↦ hd v trivial)).elim
  | succ d ih =>
    by_cases h : ∀ i, f.comp (T i) = 0
    · exact ⟨[],f,hf,fun i v ↦ LinearMap.congr_fun (h i) v,
        fun y v ↦ by simpa only [List.map_nil,List.sum_nil,Pi.zero_apply,sub_zero] using he y v⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hμ (y v) : (f.comp (T i)) (A y v) = (μ - α i) y • (f.comp (T i)) v := by
      have h := congrArg f (hα i y v)
      rw [map_sub,he,map_smul] at h
      rw [Pi.sub_apply,sub_smul]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm)
    obtain ⟨l,g,hg,hu,hg'⟩ := ih _ _ hi
      (fun v hv ↦ hd _ (apply_mem (Set.mem_range_self i) hv)) hμ
    refine ⟨i :: l,g,hg,hu,fun y v ↦ ?_⟩
    rw [hg',List.map_cons,List.sum_cons,Pi.add_apply,Pi.sub_apply,sub_sub]

variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V}

set_option maxHeartbeats 950000 in
/-- A relative ordinary weight is an ordinary weight plus a sum of roots.

Blueprint: harish_chandra.joint_shifts
-/
theorem ordinary_of_relative_joint
    (hT : Submodule.span ℂ (Set.range σ) = Submodule.span ℂ (Set.range T))
    (hg : IsFinitelyGeneratedLieAction σ)
    (hc : ∀ i j v, A i (A j v) = A j (A i v))
    (U : Submodule ℂ V) (hu : ∀ X, U ≤ U.comap (σ X)) (hs : ∀ y, U ≤ U.comap (A y))
    (μ : I → ℂ) (f : Dual ℂ V) (hn : ∃ v ∈ U, f v ≠ 0)
    (hf : ∀ X, ∀ v ∈ U, f (σ X v) = 0)
    (he : ∀ y, ∀ v ∈ U, f (A y v) = μ y • f v) :
    ∃ (l : List R) (g : Dual ℂ V), g ≠ 0 ∧ (∀ X v, g (σ X v) = 0) ∧
      ∀ y v, g (A y v) = (μ y - (l.map α).sum y) • g v := by
  obtain ⟨n,hn'⟩ := relative_order σ hg hu
  have hp := power_eq_of_span hT
  have hl (y) : power (Set.range σ) (n+1) ≤ (power (Set.range σ) (n+1)).comap (A y) := by
    rw [hp]
    refine stable _ ?_ _
    rintro _ ⟨i,rfl⟩
    have hx : A y * T i - T i * A y = α i y • T i := LinearMap.ext (hα i y)
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have := finite_truncation _ hg (n+1)
  obtain ⟨a,ha,ha',hμ⟩ := form_of_relative_weight A hc μ U _ hs hl f hn he (hn' f hf)
  rw [hp] at ha'
  obtain ⟨l,g,hg',hu',he'⟩ := joint_shifts A T α hα _ a μ ha ha' hμ
  have hle : power (Set.range σ) 1 ≤ LinearMap.ker g := by
    rw [hp]
    refine power_le ?_
    rintro _ ⟨i,rfl⟩ v _
    exact hu' i v
  exact ⟨l,g,hg',fun X v ↦ hle (apply_mem (Set.mem_range_self (f := σ) X)
    (show v ∈ power (Set.range σ) 0 from Submodule.mem_top)),he'⟩

end Langlands.HarishChandra.Jacquet
