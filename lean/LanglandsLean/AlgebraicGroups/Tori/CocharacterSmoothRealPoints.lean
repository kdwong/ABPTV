import LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential
import LanglandsLean.AlgebraicGeometry.RealPoints
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Smoothness of the original real-point cocharacters

The home node is `tori.cocharacter_differential`, in `AlgebraicGroups.Tori`.
This is standard background for the diagonal cocharacter comparison
preceding ABPTV (4.7), p. 711; it is not a separately numbered result.

Pullback of regular functions expresses every coordinate of the original
real-point cocharacter as Laurent evaluation. Integer powers on the
original real units are continuous. The original regular-function topology
therefore makes the same cocharacter continuous. For a supplied compatible
finite-dimensional real Lie structure on that point group, the existing
automatic smoothness theorem makes this actual homomorphism smooth.

## Conversion glossary

The carrier is `points` with the existing `realPointsTopology`. The
cocharacter and its point map are the existing `CocharacterGroup` and
`cocharacterRealMap`. Laurent evaluation is the original spectrum-point
construction, and all integer powers occur in the original unit group.
No new point group, topology, cocharacter, or manifold is defined.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff

namespace Langlands.Tori

set_option backward.isDefEq.respectTransparency false

private theorem continuous_laurent_real_eval (p : LaurentPolynomial ℝ) :
    Continuous (fun x : ℝˣ ↦ LaurentPolynomial.eval₂ (RingHom.id ℝ) x p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      convert! hp.add hq using 1
      funext x
      exact map_add _ p q
  | C_mul_T n a =>
      convert! (continuous_const (y := a)).mul
        (Units.continuous_val.comp (continuous_id.zpow n)) using 1
      funext x
      exact LaurentPolynomial.eval₂_C_mul_T _ _ a n

variable (G : Scheme) [G.Over (Spec (CommRingCat.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (CommRingCat.of ℝ)))]

local instance cocharacterSmoothRealPointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

/-- The original algebraic cocharacter is continuous on the original real points with their
regular-function topology.

Blueprint: tori.cocharacter_differential
-/
theorem continuous_cocharacterRealMap
    (f : CocharacterGroup (CommRingCat.of ℝ) (Grp.mk (G.asOver (Spec (.of ℝ))))) :
    Continuous (cocharacterRealMap f) := by
  apply (continuous_realPoints_iff G _).mpr
  intro r
  let p : LaurentPolynomial ℝ :=
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).hom (f.hom.hom.left.appTop r)
  have he : (fun x : ℝˣ ↦ realPointsEvaluation G (cocharacterRealMap f x) r) =
      fun x : ℝˣ ↦ LaurentPolynomial.eval₂ (RingHom.id ℝ) x p := by
    funext x
    change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
      ((gmRealPoint x ≫ f.hom.hom).left.appTop r) = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    exact gmRealPoint_appTop_eq_eval x (f.hom.hom.left.appTop r)
  rw [he]
  exact continuous_laurent_real_eval p

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [ChartedSpace H (points ℝ G ℝ)] [LieGroup I ∞ (points ℝ G ℝ)]

/-- A compatible finite-dimensional real Lie structure on the original real-point group makes the
original algebraic cocharacter smooth; smoothness is a conclusion.

Blueprint: tori.cocharacter_differential
-/
theorem contMDiff_cocharacterRealMap
    (f : CocharacterGroup (CommRingCat.of ℝ) (Grp.mk (G.asOver (Spec (.of ℝ))))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (cocharacterRealMap f) :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom (cocharacterRealMap f)
    (continuous_cocharacterRealMap G f)

end Langlands.Tori
