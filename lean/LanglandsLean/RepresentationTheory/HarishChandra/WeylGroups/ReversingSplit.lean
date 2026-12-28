import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanParity
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedInterior
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReversingSummands

/-! # Reversal of every split direction by one sign involution -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1950000 in
/-- The split Cartan supplies the sign involution once the minimal sum is given.

Blueprint: unitary_shimura.reversing_split
-/
theorem SplitCartan.reversing_split [HasCentralRadical ℂ g] (N : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (hs : Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A) ⊔
      LinearMap.range P.embedding.toLinearMap = ⊤)
    (hd : ∀ y, S.A y ∈ derivedSeries ℂ g 1) :
    ∃ θ : End ℂ g, Function.Involutive θ ∧
      (∀ v ∈ LinearMap.range P.embedding.toLinearMap, θ v = v) ∧
      (∀ v ∈ S.p ⊓ (derivedSeries ℂ g 1).toSubmodule, θ v = -v) ∧
      ∀ y v, θ ⁅S.A y,v⁆ = -⁅S.A y,θ v⁆ := by
  let L := S.p ⊓ (derivedSeries ℂ g 1).toSubmodule
  let H := LinearMap.range P.embedding.toLinearMap
  have ha (y) : S.A y ∈ L := ⟨S.sub (S.split y),hd y⟩
  have hp (y) (v) (hv : v ∈ S.p) : ⁅S.A y,v⁆ ∈ H := by
    obtain ⟨Z,hZ⟩ := S.bracket _ (ha y).1 v hv
    exact ⟨Z,hZ.symm⟩
  have hc : IsCompl H L := by
    refine ⟨S.compact_disjoint,codisjoint_iff.mpr (top_unique ?_)⟩
    rw [← hs]
    refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)) le_sup_left
    · intro V hv
      obtain ⟨x,hx⟩ := restricted_interior Δ
      obtain ⟨i,c,hi,hc,he⟩ := roots V hv
      have hz : ((c * x (R.root i) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos hc (restricted_strict hx hi)).ne'
      have hV : ⁅S.A x,V⁆ ∈ H ⊔ L := by
        obtain ⟨U,W,hW,rfl⟩ := S.decompose V
        rw [lie_add,add_comm]
        exact Submodule.mem_sup.mpr ⟨_,hp x W hW,_,S.compact_bracket (ha x).1 U,rfl⟩
      rw [he] at hV
      have h := (H ⊔ L).smul_mem ((c * x (R.root i) : ℝ) : ℂ)⁻¹ hV
      rw [inv_smul_smul₀ hz] at h
      exact h
    · rintro _ ⟨y,rfl⟩
      exact Submodule.mem_sup_right (ha y)
  obtain ⟨θ,hθ,h₁,h₂,h₃⟩ := reversing_summands H L hc
  refine ⟨θ,hθ,h₁,h₂,fun y ↦ h₃ (ad ℂ g (S.A y)) ?_ (fun V hv ↦ hp y V hv.1)⟩
  rintro _ ⟨U,rfl⟩
  exact S.compact_bracket (ha y).1 U

end Langlands.RealCoveringGroups.StandardIntegral
