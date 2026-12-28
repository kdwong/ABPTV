import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactAccretive
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient

/-! # A real differential on a compact adjoint orbit -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z)

/-- The compact directions preserve the reality of a regular coefficient.

Blueprint: harish_chandra.real_orbit
-/
theorem CompactRealForm.real_orbit (q : Dual ℂ g) (a : g)
    (h : ∀ l, (q (P.adjoint (M.a l)⁻¹ a)).im = 0) (k : M.L) (j : J) :
    (q ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆).im = 0 := by
  let F := inverseCoefficient P.rational q a
  let r := compactRestriction M.a M.continuous
  have hf (l : M.L) : (r F l).im = 0 := by
    have he : r F l = q (P.adjoint (M.a l)⁻¹ a) := inverseCoefficient_point _ _ _ _
    rw [he,h]
  obtain ⟨γ,_,hg⟩ := M.paths.tangent k j
  have hd : HasDerivAt (fun t ↦ (r F (γ t)).im) (r ((Z j).val F) k).im (0 : ℝ) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hg F)
  have hh : IsGKModule P P.adjoint (ad ℂ g) := ⟨P.rational,P.map_lie,P.differential⟩
  have he : r ((Z j).val F) k = -q ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆ :=
    inverseCoefficient_derivative hh q a (Z j) (M.a k)
  simp only [hf,he,Complex.neg_im] at hd
  exact neg_eq_zero.mp (hd.unique (hasDerivAt_const _ _))

end Langlands.HarishChandra.Jacquet
