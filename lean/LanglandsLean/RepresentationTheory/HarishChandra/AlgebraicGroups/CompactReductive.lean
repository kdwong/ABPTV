import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.ReductiveMean
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMeanInvariance
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactProbability

/-! # The algebraic closure of a compact subgroup is reductive -/

noncomputable section

open Langlands.RealCoveringGroups MeasureTheory

namespace Langlands.HarishChandra.Jacquet

variable {C H : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [CompactSpace C] [T2Space C] [Group H] {Q : ComplexAffineGroup H}

/-- Complete reducibility from the dense compact subgroup, including its components.

Blueprint: harish_chandra.compact_reductive
-/
theorem compact_reductive (s : C →* H)
    (hc : ∀ f : Q.Coord, Continuous fun k ↦ Q.point (s k) f)
    (hd : ∀ f, (∀ k, Q.point (s k) f = 0) → f = 0) : Q.IsReductive := by
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  obtain ⟨μ,hp,_,hl,_⟩ := compact_probability C
  have hi : Function.Injective (compactRestriction s hc) := by
    intro f g he
    apply sub_eq_zero.mp
    apply hd
    intro k
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun he k
  apply reductive_of_mean (compactMean s hc μ) _ (compactMean_left s hc μ hi)
  intro c
  change (∫ k, Q.point (s k) (algebraMap ℂ Q.Coord c) ∂μ) = c
  simp [AlgHom.commutes]

end Langlands.HarishChandra.Jacquet
