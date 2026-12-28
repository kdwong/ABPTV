import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactAccretive
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient

/-! # A critical point on a compact adjoint orbit -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z)

/-- The maximum of the real part of a coefficient on the adjoint orbit.

Blueprint: harish_chandra.orbit_maximum
-/
theorem CompactRealForm.orbit_maximum (q : Dual ℂ g) (a : g) :
    ∃ k : M.L, (∀ l, (q (P.adjoint (M.a l)⁻¹ a)).re ≤ (q (P.adjoint (M.a k)⁻¹ a)).re) ∧
      ∀ j, (q ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆).re = 0 := by
  let F := inverseCoefficient P.rational q a
  let r := compactRestriction M.a M.continuous
  have hf (l : M.L) : r F l = q (P.adjoint (M.a l)⁻¹ a) := inverseCoefficient_point _ _ _ _
  obtain ⟨k,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : M.L),Set.mem_univ _⟩
    (Complex.continuous_re.comp (r F).continuous).continuousOn
  have hk (l : M.L) : (r F l).re ≤ (r F k).re := hm (Set.mem_univ l)
  refine ⟨k,fun l ↦ by rw [← hf,← hf]; exact hk _,fun j ↦ ?_⟩
  obtain ⟨γ,hγ,hg⟩ := M.paths.tangent k j
  have hmax : IsLocalMax (fun t ↦ (r F (γ t)).re) (0 : ℝ) :=
    Filter.Eventually.of_forall fun t ↦ by
      change (r F (γ t)).re ≤ (r F (γ 0)).re
      rw [hγ]
      exact hk _
  have hD : HasDerivAt (fun t ↦ (r F (γ t)).re) (r ((Z j).val F) k).re (0 : ℝ) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hg F)
  have hx := hmax.hasDerivAt_eq_zero hD
  have hh : IsGKModule P P.adjoint (ad ℂ g) := ⟨P.rational,P.map_lie,P.differential⟩
  have hd : r ((Z j).val F) k = -q ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆ :=
    inverseCoefficient_derivative hh q a (Z j) (M.a k)
  rwa [hd,Complex.neg_re,neg_eq_zero] at hx

end Langlands.HarishChandra.Jacquet
