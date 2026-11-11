import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeSpecializationDominance
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Regularity of the original real geometric Borel

The actual complexified Borel is smooth and geometrically connected by its
definition. Smoothness descends along the faithfully flat field extension.
Connectedness after every algebraically closed extension follows by embedding
the complex field into that extension and comparing the actual pullbacks.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "bRC" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

local instance geometricBorelRegularityAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The geometric Borel hypothesis implies smoothness and geometric
connectedness of the original real subgroup scheme.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem smooth_geometricallyConnected_of_geometricBorel
    (G : Grp (Over (Spec RR))) (B : Subobject G)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) :
    Smooth (B : Grp (Over (Spec RR))).X.hom ∧
      GeometricallyConnected (B : Grp (Over (Spec RR))).X.hom := by
  let A := (B : Grp (Over (Spec RR)))
  let AC := (Over.pullback bRC).mapGrp.obj A
  let Q := (baseChangeSubgroup bRC G B : Grp (Over (Spec CC)))
  let e := baseChangeSubgroupIso bRC G B
  let : IsIso e.inv.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over (Spec CC))) ⋙ Over.forget (Spec CC)).map e.inv))
  let : Smooth Q.X.hom := hB.2.1.1.2.1
  let : GeometricallyConnected Q.X.hom := hB.2.1.1.2.2.2.2
  have hsm : Smooth AC.X.hom := by
    rw [← e.inv.hom.hom.w]
    infer_instance
  have hconn : GeometricallyConnected AC.X.hom := by
    rw [← e.inv.hom.hom.w]
    rw [MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyConnected)
      e.inv.hom.hom.left]
    infer_instance
  have hsmA : Smooth A.X.hom :=
    MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := A.X.hom) (g := bRC)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm
  refine ⟨hsmA, ?_⟩
  apply geometricallyConnected_of_connected_algClosed_scalarExtension A.X.hom
  intro E _ _ _
  let i : ℂ →ₐ[ℝ] E := IsAlgClosed.lift
  let b := Spec.map (CommRingCat.ofHom i.toRingHom)
  have hb : b ≫ bRC = Spec.map (CommRingCat.ofHom (algebraMap ℝ E)) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact i.comp_algebraMap
  let : GeometricallyConnected (pullback.snd A.X.hom bRC) := hconn
  have hE : ConnectedSpace ↥(pullback (pullback.snd A.X.hom bRC) b) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have h := (pullbackLeftPullbackSndIso A.X.hom bRC b).hom.homeomorph.connectedSpace_iff.mp hE
  exact hb ▸ h

end Langlands.RealCoveringGroups
