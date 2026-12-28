import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLevi

/-! # Restrict the parameter family without changing the parabolics -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K C g p q m : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] [LieRing m] [LieAlgebra ℂ m]
  [AddCommGroup Ω] [Module ℂ Ω]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e₀ : PairEmbedding M P}
  {U : Splitting e₀ p} {U' : Splitting e₀ q} {D : Ω →ₗ[ℂ] m} {α : Module.Dual ℂ Ω}

universe u

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg WallLevi.red
  WallLevi.compactRed WallLevi.ar WallLevi.aa WallLevi.br WallLevi.ba WallLevi.br' WallLevi.ba'

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1750000 in
/-- Restrict to any subspace of the image of the split family.

Blueprint: harish_chandra.wall_levi_restriction
-/
theorem WallLevi.on_subspace (L : WallLevi.{u} U U' D α)
    (S : Submodule ℂ m) (hS : S ≤ LinearMap.range D) :
    ∃ (β : Module.Dual ℂ S) (W : WallLevi.{u} U U' S.subtype β),
      Set.range W.e.i = Set.range L.e.i := by
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  let t := s.comp (Submodule.inclusion hS)
  have ht (z : S) : D (t z) = S.subtype z :=
    congrArg Subtype.val (LinearMap.congr_fun hs (Submodule.inclusion hS z))
  let d : WallDirection L.e L.n S.subtype (α.comp t) :=
    { b := L.W.b
      derived := L.W.derived
      transverse := fun z Y ↦ by rw [← ht];exact L.W.transverse (t z) Y
      rank := L.W.rank
      compact := L.W.compact
      p := L.W.p
      q := L.W.q
      ambient := L.W.ambient
      inner := L.W.inner
      pos := L.W.pos
      pos' := L.W.pos' }
  refine ⟨α.comp t,{
    H := L.H
    l := L.l
    Q := L.Q
    e := L.e
    n := L.n
    a := L.a
    A := L.A
    b := L.b
    B := L.B
    b' := L.b'
    B' := L.B'
    inclusion := L.inclusion
    source := L.source
    target := L.target
    W := d
    opposite := L.opposite
    stabilizer := L.stabilizer
    fixed := ?_
    cartan := L.cartan
  },rfl⟩
  intro k z
  rw [← ht]
  exact L.fixed k (t z)

end Langlands.HarishChandra.Parabolic
