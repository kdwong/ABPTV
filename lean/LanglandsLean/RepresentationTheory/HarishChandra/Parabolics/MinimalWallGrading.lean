import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftRadicalBrackets
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLeviRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ComplexSplitFamily
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanWallRank

/-! # Minimal wall data from graded conjugation -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module TensorProduct

namespace Langlands.HarishChandra.Parabolic

universe w

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

variable {V K g u q' : Type*} {C m p q : Type w} [Group K] [Group C]
  [AddCommGroup V] [Module ℝ V] [LieRing g] [LieAlgebra ℂ g]
  [LieRing m] [LieAlgebra ℂ m] [HasCentralRadical ℂ m]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing q'] [LieAlgebra ℂ q'] [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} [HasCentralRadical ℂ M.group.Lie]
  {e : PairEmbedding M P} {J : V →ₗ[ℝ] m} {i : u →ₗ⁅ℂ⁆ g}
  {A : Splitting e p} {B : Splitting e q} {B' : Splitting e q'} {x y : V}
  {Z : V × V → g} {s : V × V → V × V} {k : K} {α : Dual ℂ (ℂ ⊗[ℝ] V)}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3250000 in
/-- The conjugate gradings furnish a minimal wall with the half trace of the initial splitting.

Blueprint: harish_chandra.minimal_wall_grading
-/
theorem minimal_wall_grading
    (hs : IsSplitLevi M (fun v : V × V ↦ J v.1 + Complex.I • J v.2))
    (he : ∀ v : V × V, e.b (J v.1 + Complex.I • J v.2) = Z v)
    (ho : Opposite A B' (J x)) (hB : B.IsGradedBy (J y))
    (hz : ∀ X, ⁅e.b (J y),X⁆ = 0 ↔ ∃ Y, e.b Y = X)
    (hr : LinearMap.range i.toLinearMap = positivePart (e.b (J x)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ v, θ (Z v) = -Z v)
    (hk : ∀ v, P.adjoint k (Z v) = Z (s v)) (hy : P.adjoint k (e.b (J x)) = e.b (J y))
    (L : WallLevi.{w} A B (splitExtension J) α) (hm : k ∈ Set.range L.e.i) :
    Nonempty (MinimalWallLevi.{w} P i Z
      (fun v ↦ halfTrace A.r (A.t (J v.1 + Complex.I • J v.2))) s) := by
  let Y := fun v : V × V ↦ J v.1 + Complex.I • J v.2
  have hS : Submodule.span ℂ (Set.range Y) ≤ LinearMap.range (splitExtension J) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℝ] v.1 + Complex.I ⊗ₜ[ℝ] v.2,by
      rw [map_add,splitExtension_tmul,splitExtension_tmul,one_smul]⟩
  obtain ⟨β,W,hW⟩ := L.on_subspace _ hS
  have hx (X) : ⁅e.b (J x),X⁆ = 0 ↔ ∃ Y, e.b Y = X := by
    rw [ho.centralizer]
    exact exists_congr fun _ ↦ eq_comm
  obtain ⟨ψ,φ,_,hψ,hφ⟩ := ho.isGradedBy.conjugate hB hx hz hy
  refine ⟨{
    C := C
    m := m
    M := M
    e := e
    Y := Y
    split := hs
    inclusion := he
    p := p
    A := A
    q := q
    B := B
    k := k
    representative := hk
    radical := ?_
    onto := ?_
    isomorphism := ψ
    transport := hψ
    kernel := fun X ↦ by
      rw [hφ]
      exact ⟨fun h ↦ φ.injective (h.trans (map_zero φ).symm),fun h ↦ by rw [h,map_zero]⟩
    grading := ?_
    compact := fun v U ↦ cartan_wall_compact θ hθ (ht v) U
    source := fun _ ↦ rfl
    α := β
    wall := W
    member := hW.symm ▸ hm
  }⟩
  · intro X hX
    have hh := (ho.isGradedBy.projection X 0).mp hX
    rw [map_zero,sub_zero,← hr] at hh
    exact hh
  · intro U
    apply (ho.isGradedBy _ 0).mpr
    rw [map_zero,sub_zero,← hr]
    exact ⟨U,rfl⟩
  refine ⟨(x,0),fun X hX ↦ ?_⟩
  obtain ⟨T,hT⟩ := ho.bracket_onto X hX
  refine ⟨T.val,?_⟩
  change ⁅A.t (J x + Complex.I • J 0),T.val⁆ = X
  rw [map_zero,smul_zero,add_zero,hT]

end Langlands.HarishChandra.Parabolic
