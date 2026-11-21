import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicIsogenyCenter

/-! # Root character values at central complex points -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] adjointWeightPointTopology adjointWeightPointChart
  adjointWeightPointLieGroup adjointWeightAmbientAffine adjointWeightAmbientT2
  adjointWeightMinSmoothness

local notation "RR" => CommRingCat.of ℝ
local notation "Base" => Spec RR
local notation "IG" G:arg => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A torus character with a nonzero algebraic adjoint weight vector takes
the value one at a complex point whose image is central.

Blueprint: unitary_shimura.geometric_center_root_characters
-/
theorem characterCoordinate_eq_one_of_complex_center
    (G T : Scheme) [G.Over Base] [IsAlgebraicGroup G Base] [Smooth (G ↘ Base)]
    [T.Over Base] [GrpObj (T.asOver Base)] [IsAffine T]
    (j : T ⟶ G) [j.IsOver Base]
    (χ : CharacterGroup RR (Grp.mk (T.asOver Base)))
    (v : GroupLieAlgebra (IG G) (points ℝ G ℝ)) (hv : v ≠ 0)
    (hweight : IsAlgebraicAdjointWeight G T j χ v)
    (p : points ℝ T ℂ) (hp : p ≫ j.asOver Base ∈ Subgroup.center (points ℝ G ℂ)) :
    pointAlgHom T p (characterCoordinate RR χ) = 1 := by
  let : Algebra ℝ Γ(G, ⊤) :=
    AlgHomPointsPresheaf.gammaAlgebra RR (G.asOver Base)
  let A := Grp.mk (G.asOver Base)
  let : IsAffine A.X.left := inferInstanceAs (IsAffine G)
  let : Smooth A.X.hom := inferInstanceAs (Smooth (G ↘ Base))
  let z := points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ) (p ≫ j.asOver Base)
  have hz : z ∈ Subgroup.center (points ℝ G (DualNumber ℂ)) := by
    have h := complexPoint_map_mem_center A (p ≫ j.asOver Base) hp (DualNumber ℂ)
    exact h
  let q := (realPointTangent G (1 : points ℝ G ℝ) v).val
  let c := pointAlgHom T p (characterCoordinate RR χ)
  let w := points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1) q
  have he : MulAut.conj z w = points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c) q :=
    hweight ℂ p
  rw [MulAut.conj_apply, ← Subgroup.mem_center_iff.mp hz w,
    mul_assoc, mul_inv_cancel, mul_one] at he
  have hn : ∃ a : Γ(G, ⊤), (pointAlgHom G q a).snd ≠ 0 := by
    by_contra! h
    apply hv
    apply injective_realPointTangent_one G
    apply Subtype.ext
    apply (pointAlgHomEquiv G).injective
    change pointAlgHom G q =
      pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) 0).val
    apply AlgHom.ext
    intro a
    change pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) v).val a =
      pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) 0).val a
    rw [pointAlgHom_realTangent_coordinates, pointAlgHom_realTangent_coordinates, map_zero]
    apply TrivSqZeroExt.ext
    · rfl
    · have hh := h a
      change (pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) v).val a).snd = 0 at hh
      rw [pointAlgHom_realTangent_coordinates] at hh
      exact hh
  obtain ⟨a, ha⟩ := hn
  have hs := congrArg (fun t : points ℝ G (DualNumber ℂ) ↦ (pointAlgHom G t a).snd) he
  change (pointAlgHom G
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1) q) a).snd =
    (pointAlgHom G
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c) q) a).snd at hs
  simp only [pointAlgHom_points_map, AlgHom.comp_apply, dualNumberBaseChange_apply,
    TrivSqZeroExt.snd_mk] at hs
  exact (mul_right_cancel₀ ((map_ne_zero (Algebra.ofId ℝ ℂ)).mpr ha) hs).symm

end Langlands.RealCoveringGroups
