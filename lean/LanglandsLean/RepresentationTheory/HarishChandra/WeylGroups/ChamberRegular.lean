import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.FixedMinimalSum
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedMinimalRadical
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitSum

/-! # The fixed Lie algebra and the centralizer at every interior split element -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]


set_option maxHeartbeats 2550000 in
/-- Both signs follow from a single grading and the chamber decomposition.

Blueprint: unitary_shimura.chamber_regular
-/
theorem CartanPresentation.chamber_regular
    (L : Dual ℝ X →ₗ[ℝ] g) (hL : ∀ x, L x = -e.b (C.H₀ (x,0)))
    (ha : ∀ v ∈ Submodule.span ℂ (Set.range L), ∀ w ∈ Submodule.span ℂ (Set.range L), ⁅v,w⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    (∀ v, θ v = v → ∃ U, P.embedding U = v) ∧
    (∀ v ∈ Submodule.span ℂ (Set.range L), θ v = -v) ∧
    ∀ x : Dual ℝ X, (∀ j ∈ b.support, 0 < x (R.root j)) →
      ∀ v, θ v = -v → ⁅v,L x⁆ = 0 → v ∈ Submodule.span ℂ (Set.range L) := by
  let T := Submodule.span ℂ (Set.range L)
  have hm (v) (hv : v ∈ T) : θ v = -v := by
    have hh : T ≤ LinearMap.ker (θ.toLinearMap + 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,rfl⟩
      change θ (L x) + L x = 0
      rw [hL,map_neg,ht,neg_neg,add_neg_cancel]
    exact eq_neg_of_add_eq_zero_left (show θ v + v = 0 from hh hv)
  obtain ⟨U,hi,hu⟩ := C.graded_minimal_radical hc
  have hs := C.minimal_split_sum (L := L) hi (fun y ↦ by
    rw [← neg_neg (e.b _),← hL]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨y,rfl⟩))
  have hd (x : Dual ℝ X) (hx : ∀ j ∈ b.support, 0 < x (R.root j)) :
      (∀ v, θ v = v → v ∈ LinearMap.range P.embedding.toLinearMap) ∧
      (∀ v, θ v = -v → ⁅e.b (C.H₀ (x,0)),v⁆ = 0 → v ∈ T) := by
    let D := ad ℂ g (e.b (C.H₀ (x,0)))
    refine fixed_minimal_sum D θ.toLinearMap _ _ _ ?_ ?_ ?_ ?_ hs
    · intro v
      change θ ⁅e.b (C.H₀ (x,0)),v⁆ = -⁅e.b (C.H₀ (x,0)),θ v⁆
      rw [θ.map_lie,ht,neg_lie]
    · refine Submodule.span_le.mpr fun v hv ↦ ?_
      obtain ⟨j,c,hj,hc',hw⟩ := hu v hv
      have h : ((c * x (R.root j) : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} :=
        mul_pos hc' (restricted_strict hx hj)
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h (End.mem_eigenspace_iff.mpr (hw x)))
    · intro v hv
      refine ⟨?_,hm v hv⟩
      have h := ha (L x) (Submodule.subset_span ⟨x,rfl⟩) v hv
      rw [hL,neg_lie,neg_eq_zero] at h
      exact h
    · rintro _ ⟨Y,rfl⟩
      exact hK Y
  obtain ⟨x,hx,_⟩ := hc
  refine ⟨(hd x hx).1,hm,fun y hy v hv h ↦ (hd y hy).2 v hv ?_⟩
  rw [hL,lie_neg,neg_eq_zero] at h
  rw [← lie_skew,h,neg_zero]

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.chamber_regular
-/
theorem CartanChamber.chamber_regular
    (L : Dual ℝ X →ₗ[ℝ] g) (hL : ∀ x, L x = -e.b (C.H₀ (x,0)))
    (ha : ∀ v ∈ Submodule.span ℂ (Set.range L), ∀ w ∈ Submodule.span ℂ (Set.range L), ⁅v,w⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    (∀ v, θ v = v → ∃ U, P.embedding U = v) ∧
    (∀ v ∈ Submodule.span ℂ (Set.range L), θ v = -v) ∧
    ∀ x : Dual ℝ X, (∀ j ∈ b.support, 0 < x (R.root j)) →
      ∀ v, θ v = -v → ⁅v,L x⁆ = 0 → v ∈ Submodule.span ℂ (Set.range L) :=
  C.toCartanPresentation.chamber_regular L hL ha θ hK ht hc

end Langlands.RealCoveringGroups.StandardIntegral
