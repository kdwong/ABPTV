import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremalPair
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower

/-! # Opposite directions for a regular grading -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {N : Set g} {a : g} {i : u →ₗ⁅ℂ⁆ g} {χ : ℂ}

universe w

/-- Data for the two minimal radicals, independent of any inducing module.

Blueprint: harish_chandra.opposite_frame
-/
structure OppositeFrame (P : HarishChandraPair K g) (N : Set g) (i : u →ₗ⁅ℂ⁆ g) (a : g) where
  I : Type
  J : Type
  [splitFinite : Fintype I]
  [compactFinite : Fintype J]
  [decide : DecidableEq J]
  H : I → g
  Z : J → P.group.Lie
  X : J → g
  α : J → ℝ
  compact : CompactRealForm P.group Z
  extremal : ExtremalPair.{w} P N H a X
  commute : ∀ s t : Option I, ⁅s.elim a H,t.elim a H⁆ = 0
  normalize : ∀ s : Option I, ∀ U ∈ N, ⁅s.elim a H,U⁆ ∈ Submodule.span ℂ N
  nonneg : ∀ s, 0 ≤ α s
  weight : ∀ s, ⁅a,X s⁆ = -(α s : ℂ) • X s
  span : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (Set.range fun s : {s // 0 < α s} ↦ X s.val)
  b : I → P.group.Coord
  c : J → P.group.Coord
  B : J → I → P.group.Coord
  C : Matrix J J P.group.Coord
  grading : IsIwasawaExpansion P N H Z a a b c
  directions : ∀ j, IsIwasawaExpansion P N H Z (X j) 0 (B j) (C j)
  cone : ∀ k l, 0 ≤ (P.group.point (compact.a k) (b l)).re ∧
    (P.group.point (compact.a k) (b l)).im = 0
  real : ∀ k j, (P.group.point (compact.a k) (c j)).im = 0
  transverse : P.group.point 1 C.det ≠ 0

attribute [instance] OppositeFrame.splitFinite OppositeFrame.compactFinite OppositeFrame.decide

set_option maxHeartbeats 920000 in
/-- A specified grading exponent occurs on a joint ordinary form.

Blueprint: harish_chandra.opposite_joint
-/
theorem OppositeFrame.joint_weight (M : OppositeFrame P N i a)
    [Module.Finite ℂ (V ⧸ power (σ '' N) 1)]
    (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ v ∈ power (σ '' N) 1, f v = 0)
    (he : ∀ v, f (σ a v) = χ • f v) :
    ∃ (μ : M.I → ℂ) (q : Dual ℂ V), q ≠ 0 ∧ (∀ U ∈ N, ∀ v, q (σ U v) = 0) ∧
      (∀ v, q (σ a v) = χ • q v) ∧ ∀ j v, q (σ (M.H j) v) = μ j • q v := by
  let A (s : Option M.I) := σ (s.elim a M.H)
  have hc (s t v) : A s (A t v) = A t (A s v) := by
    have h := congrArg σ (M.commute s t)
    rw [σ.map_lie,Ring.lie_def,map_zero,sub_eq_zero] at h
    exact LinearMap.congr_fun h v
  have hs (s) : ∀ v ∈ power (σ '' N) 1, A s v ∈ power (σ '' N) 1 := by
    refine fun v hv ↦ stable _ ?_ 1 hv
    rintro _ ⟨U,hU,rfl⟩
    have hm := Submodule.mem_map_of_mem (p := Submodule.span ℂ N)
      (f := σ.toLinearMap) (M.normalize s U hU)
    rw [Submodule.map_span] at hm
    change σ ⁅s.elim a M.H,U⁆ ∈ Submodule.span ℂ (σ '' N) at hm
    rw [σ.map_lie,Ring.lie_def] at hm
    exact hm
  obtain ⟨η,q,hq,hn,hη,hχ⟩ := common_eigenform A hc _ hs none hf hu he
  exact ⟨fun j ↦ η (some j),q,hq,fun U hU v ↦ hn _
      (apply_mem (show σ U ∈ σ '' N from ⟨U,hU,rfl⟩)
        (show v ∈ power (σ '' N) 0 from by rw [power]; trivial)),
    fun v ↦ hχ ▸ hη none v,fun j ↦ hη (some j)⟩

end Langlands.HarishChandra.Jacquet
