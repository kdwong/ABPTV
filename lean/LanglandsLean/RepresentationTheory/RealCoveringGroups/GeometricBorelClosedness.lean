import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelRegularity
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Closedness of the original geometric Borel

The finite complex scalar extension gives universal closedness of the
original subgroup inclusion. Its monomorphism and finite type then give
closedness by the proper-monomorphism criterion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "bRC" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

local instance geometricBorelClosednessAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem complexifiedBorel_inv_comp_arrow
    (G : Grp (Over (Spec RR))) (B : Subobject G) :
    (baseChangeSubgroupIso bRC G B).inv ≫ (baseChangeSubgroup bRC G B).arrow =
      ((Over.pullback bRC).mapGrp).map B.arrow := by
  let : Mono B.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map B.arrow))
  let : Mono ((Over.pullback bRC).map B.arrow.hom.hom) := inferInstance
  let : Mono (((Over.pullback bRC).mapGrp).map B.arrow) :=
    (Grp.forget _).mono_of_mono_map
      (inferInstanceAs (Mono ((Over.pullback bRC).map B.arrow.hom.hom)))
  unfold baseChangeSubgroupIso baseChangeSubgroup
  exact Subobject.underlyingIso_arrow _

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Closedness of the original subgroup inclusion follows from the actual
geometric Borel hypothesis, without an additional closedness hypothesis.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem isClosedSubgroupScheme_of_geometricBorel
    (G : Grp (Over (Spec RR))) (B : Subobject G)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) : IsClosedSubgroupScheme G B := by
  let A := (B : Grp (Over (Spec RR)))
  let j := B.arrow.hom.hom.left
  let φ := ((Over.pullback bRC).map B.arrow.hom.hom).left
  let e := baseChangeSubgroupIso bRC G B
  let : Mono B.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map B.arrow))
  let : Mono j := inferInstanceAs (Mono B.arrow.hom.hom.left)
  let : IsIso e.inv.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over (Spec CC))) ⋙ Over.forget (Spec CC)).map e.inv))
  let : IsClosedImmersion (baseChangeSubgroup bRC G B).arrow.hom.hom.left := hB.2.1.1.1
  have hφ : IsClosedImmersion φ := by
    have he := congrArg (fun f ↦ f.hom.hom.left) (complexifiedBorel_inv_comp_arrow G B)
    simp only [Grp.comp_hom_hom, Over.comp_left] at he
    change IsClosedImmersion (((Over.pullback bRC).mapGrp).map B.arrow).hom.hom.left
    rw [← he]
    infer_instance
  let := hφ
  let : IsFinite bRC := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have hf : φ ≫ pullback.fst G.X.hom bRC = pullback.fst A.X.hom bRC ≫ j := by
    simp [φ, A, j, Over.pullback_map_left]
  let : UniversallyClosed (pullback.fst A.X.hom bRC ≫ j) := by
    rw [← hf]
    infer_instance
  let : UniversallyClosed j := UniversallyClosed.of_comp_surjective
    (pullback.fst A.X.hom bRC) j
  let : Smooth A.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : LocallyOfFiniteType (j ≫ G.X.hom) := by
    change LocallyOfFiniteType (B.arrow.hom.hom.left ≫ G.X.hom)
    rw [B.arrow.hom.hom.w]
    infer_instance
  let : LocallyOfFiniteType j := locallyOfFiniteType_of_comp j G.X.hom
  let : IsProper j := {}
  exact (IsClosedImmersion.iff_isProper_and_mono j).mpr ⟨inferInstance, inferInstance⟩

end Langlands.RealCoveringGroups
