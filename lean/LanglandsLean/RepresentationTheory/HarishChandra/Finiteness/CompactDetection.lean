import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.LeastSpaceBound
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.LeastCompactSpace

/-! # A single compact spectral subspace meets all nonzero submodules -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {X : ι → g} {d a : ι → ι → ι → ℝ} {l : ι}
  {I : Type*} [Fintype I] {q : I → Module.Dual ℝ V} {e : ι → I → I → ℝ}


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "C₀" => laplacian (fun i ↦ σ (P.embedding (z i)))
set_option maxHeartbeats 1350000 in
/-- A uniform finite set of compact types detects every nonzero submodule.

Blueprint: harish_chandra.compact_detection
-/
theorem IsCompactForm.detect (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (ha : IsAdapted P z X d a l)
    (hsep : ∀ v : V, v ≠ 0 → ∃ k m, q m (ρ k v) ≠ 0)
    (he : ∀ i m v, q m (σ (X i) v) - q m (σ (P.embedding (z i)) v) =
      ∑ j, e i m j * q j v)
    (hfin : ∀ b, Module.Finite ℂ (sublevel (fun i ↦ σ (P.embedding (z i))) b)) :
    ∃ r : ℝ, ∀ S : Subrepresentation (joint ρ σ), S ≠ ⊥ →
      ∃ w ∈ S, w ∈ sublevel (fun i ↦ σ (P.embedding (z i))) r ∧ w ≠ 0 := by
  let R (j l) := -(∑ i, ∑ k, a i j k * a i k l)
  obtain ⟨b₁,h₁⟩ := (Set.finite_range (fun p : ι × I ↦ ∑ k, |e p.1 p.2 k|)).bddAbove
  obtain ⟨b₂,h₂⟩ := (Set.finite_range (fun p : ι × ι ↦ ∑ k, |d p.1 p.2 k|)).bddAbove
  obtain ⟨b₃,h₃⟩ := (Set.finite_range
    (fun j ↦ (∑ i, ∑ k, |-2 * a i j k|) + ∑ k, |R j k|)).bddAbove
  let b := max 1 (max (b₁ + 1) b₂)
  let L := max 0 b₃
  have he' (i m) : (∑ k, |e i m k|) ≤ b - 1 :=
    le_sub_iff_add_le.mpr ((add_le_add_left (h₁ ⟨(i,m),rfl⟩) 1).trans
      ((le_max_left ..).trans (le_max_right ..)))
  have hd' (i j) : (∑ k, |d i j k|) ≤ b :=
    (h₂ ⟨(i,j),rfl⟩).trans ((le_max_right ..).trans (le_max_right ..))
  have hL' (j) : (∑ i, ∑ k, |-2 * a i j k|) + ∑ k, |R j k| ≤ L :=
    (h₃ ⟨j,rfl⟩).trans (le_max_right ..)
  let n : ℝ := Fintype.card ι
  let B := (8 * ((n*b^2+L*b)^4+n*L*(b+3)*b*(n*(L*b)*(L*(L*b))+1)))^2
  refine ⟨max 1 B,fun S hs ↦ ?_⟩
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ S, x ≠ 0 := by
    by_contra! hh
    exact hs (bot_unique fun x hx ↦ show x = 0 from hh _ hx)
  obtain ⟨c,W,hw,hwS,hw₀,hc,hmin⟩ := hz.least_space h hfin S hx hx'
  obtain ⟨U,hu,huS,hwu,hX⟩ := compact_enlargement h S hwS hw X
  obtain ⟨w,hw',hw₁⟩ := hw₀
  refine ⟨w,hwS hw',mem_sublevel ?_ (hc w hw'),hw₁⟩
  rcases le_total c 1 with h₀ | h₀
  · exact h₀.trans (le_max_left ..)
  exact (hz.least_space_bound h ha hsep he W U ⟨w,hw',hw₁⟩ hwu hX h₀ hc
    (fun r y hy ↦ hmin r y (huS hy)) (fun _ _ ↦ rfl)
    (le_max_left ..) (le_max_left ..) he' hd' hL').trans (le_max_right ..)

end Langlands.HarishChandra.Casimir
