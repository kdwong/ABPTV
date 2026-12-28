import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerDense
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.FixingClosure

/-! # Vanishing of regular functions on an algebraic stabilizer -/

noncomputable section

open MeasureTheory Set Module Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

/-- The compact points detect every regular function on the complex stabilizer.

Blueprint: harish_chandra.stabilizer_vanishing
-/
theorem stabilizer_vanishing (h : G.IsRational ρ) (S : Set V) {σ : V →ₗ⋆[ℂ] V}
    (hs : ∀ v ∈ S, ∀ u, σ (ρ (M.a u)⁻¹ v) = ρ (M.a u)⁻¹ v)
    (f : G.Coord) (hf : ∀ u, (∀ v ∈ S, ρ (M.a u) v = v) → G.point (M.a u) f = 0)
    (z : K) (hz : ∀ v ∈ S, ρ z v = v) : G.point z f = 0 := by
  obtain ⟨H,hH,A,j,_,hker,_⟩ := M.fixing_closure.{_,_,_,0} h S
  have hc (u) (hu : ∀ v ∈ S, ρ (M.a u) v = v) : M.a u ∈ Set.range j.i :=
    (j.mem_range _).mpr (fun a ha ↦ (hker a).mp ha u hu)
  exact (j.mem_range _).mp (M.stabilizer_dense h S hs j hc z hz) f ((hker f).mpr hf)

end Langlands.HarishChandra.Jacquet.CompactRealForm
