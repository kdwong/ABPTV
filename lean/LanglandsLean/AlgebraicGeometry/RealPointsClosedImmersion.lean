import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.AlgebraicGeometry.AlgebraicSubgroup
import Mathlib.RingTheory.Ideal.Maps

/-!
# Closed immersions on real points

An actual closed immersion over the real field into an affine group scheme
induces a closed embedding of the existing real-points carriers for the
regular-function topology. Its image consists exactly of the common zeros
of the kernel of the pullback on global regular functions. The immersion
need not preserve the group operations. Its source is affine because its
target is affine and the morphism is a closed immersion.

The subgroup consequence concerns the existing `Subobject` and its actual
Yoneda point subgroup. All topologies remain opt-in, as in `RealPoints`.

## Knowledge base

The home node is `affine_group_schemes.real_points_closed_immersion`, in
`AlgebraicGroups.AffineGroupSchemes`. No smooth structure or identification
with an independently chosen Lie group is asserted.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Topology
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry

/-- A morphism to an affine scheme factors through an affine quotient when the pullback
annihilates the ideal of the quotient. -/
theorem affine_factor_of_ker_le {X H G : Scheme} [IsAffine H] [IsAffine G]
    (f : H ⟶ G) (hf : Function.Surjective f.appTop) (p : X ⟶ G)
    (hp : RingHom.ker f.appTop.hom ≤ RingHom.ker p.appTop.hom) :
    ∃ q : X ⟶ H, q ≫ f = p := by
  let h : Γ(H, ⊤) →+* Γ(X, ⊤) :=
    f.appTop.hom.liftOfSurjective hf ⟨p.appTop.hom, hp⟩
  have hcomp : f.appTop ≫ CommRingCat.ofHom h = p.appTop := by
    apply CommRingCat.hom_ext
    exact RingHom.liftOfSurjective_comp _ _ _
  refine ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom h) ≫ H.isoSpec.inv, ?_⟩
  calc
    _ = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom h) ≫
        Spec.map f.appTop ≫ G.isoSpec.inv := by
      simp only [Category.assoc, ← Scheme.isoSpec_inv_naturality f]
    _ = X.toSpecΓ ≫ Spec.map p.appTop ≫ G.isoSpec.inv := by
      rw [← Spec.map_comp_assoc, hcomp]
    _ = p ≫ G.toSpecΓ ≫ G.isoSpec.inv := by
      rw [← Scheme.toSpecΓ_naturality_assoc]
    _ = p := by rw [Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

variable {H G : Scheme} [H.Over (Spec (.of ℝ))] [G.Over (Spec (.of ℝ))]
    [GrpObj (H.asOver (Spec (.of ℝ)))] [GrpObj (G.asOver (Spec (.of ℝ)))]

local instance : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G
local instance : TopologicalSpace (points ℝ H ℝ) := realPointsTopology H

set_option backward.isDefEq.respectTransparency false in
/-- A real point belongs to the image of a closed immersion precisely when
every regular function in the kernel of pullback vanishes at that point.

Blueprint: affine_group_schemes.real_points_closed_immersion
-/
theorem realPoints_mem_range_iff_vanish [IsAffine G]
    (f : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    [IsClosedImmersion f.left] (p : points ℝ G ℝ) :
    p ∈ Set.range (fun q : points ℝ H ℝ ↦ q ≫ f) ↔
      ∀ a : Γ(G, ⊤), f.left.appTop a = 0 → realPointsEvaluation G p a = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ a ha
    rw [realPointsEvaluation_postcomp, ha]
    change (Scheme.ΓSpecIso (.of ℝ)).hom (q.left.appTop 0) = 0
    rw [map_zero q.left.appTop.hom]
    exact map_zero (Scheme.ΓSpecIso (.of ℝ)).hom.hom
  · intro hp
    obtain ⟨hH, hf⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine
      (X := H) (Y := G) f.left
    have : IsAffine H := hH
    have hker : RingHom.ker f.left.appTop.hom ≤ RingHom.ker p.left.appTop.hom := by
      intro a ha
      change p.left.appTop a = 0
      apply (Scheme.ΓSpecIso (.of ℝ)).commRingCatIsoToRingEquiv.injective
      change realPointsEvaluation G p a = (Scheme.ΓSpecIso (.of ℝ)).hom 0
      rw [show (Scheme.ΓSpecIso (.of ℝ)).hom 0 = 0 from
        map_zero (Scheme.ΓSpecIso (.of ℝ)).hom.hom]
      exact hp a ha
    obtain ⟨q, hq⟩ := affine_factor_of_ker_le (H := H) (G := G) f.left hf p.left hker
    let q' : points ℝ H ℝ := Over.homMk q (by
      change q ≫ (H.asOver (Spec (.of ℝ))).hom = (specOver ℝ ℝ).hom
      rw [← f.w, ← Category.assoc, hq]
      exact p.w)
    refine ⟨q', ?_⟩
    apply Over.OverMorphism.ext
    exact hq

/-- The real-point image of a closed immersion into an affine scheme is closed
for the regular-function topology.

Blueprint: affine_group_schemes.real_points_closed_immersion
-/
theorem isClosed_range_realPoints_closedImmersion [IsAffine G]
    (f : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    [IsClosedImmersion f.left] :
    IsClosed (Set.range (fun q : points ℝ H ℝ ↦ q ≫ f)) := by
  have heq : Set.range (fun q : points ℝ H ℝ ↦ q ≫ f) =
      ⋂ a : Γ(G, ⊤), ⋂ (_ : f.left.appTop a = 0),
        {p : points ℝ G ℝ | realPointsEvaluation G p a = 0} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact realPoints_mem_range_iff_vanish f p
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_realPointsEvaluation G a) continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion into an affine scheme induces a topological embedding
on its existing real points.

Blueprint: affine_group_schemes.real_points_closed_immersion
-/
theorem isEmbedding_realPoints_closedImmersion [IsAffine G]
    (f : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    [IsClosedImmersion f.left] :
    IsEmbedding (fun q : points ℝ H ℝ ↦ q ≫ f) := by
  obtain ⟨hH, hf⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine
    (X := H) (Y := G) f.left
  have : IsAffine H := hH
  let v : points ℝ G ℝ → (Γ(H, ⊤) → ℝ) :=
    fun p a ↦ realPointsEvaluation G p (Function.surjInv hf a)
  have hv : Continuous v := continuous_pi fun a ↦
    continuous_realPointsEvaluation G (Function.surjInv hf a)
  have heq : v ∘ (fun q : points ℝ H ℝ ↦ q ≫ f) = realPointsEvaluation H := by
    funext q a
    exact (realPointsEvaluation_postcomp f q (Function.surjInv hf a)).trans
      (congrArg (realPointsEvaluation H q) (Function.rightInverse_surjInv hf a))
  apply IsEmbedding.of_comp (continuous_realPoints_postcomp f) hv
  rw [heq]
  exact (realPointsEvaluation_injective H).isEmbedding_induced

/-- A closed immersion into an affine scheme induces a closed embedding
on its existing real points.

Blueprint: affine_group_schemes.real_points_closed_immersion
-/
theorem isClosedEmbedding_realPoints_closedImmersion [IsAffine G]
    (f : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    [IsClosedImmersion f.left] :
    IsClosedEmbedding (fun q : points ℝ H ℝ ↦ q ≫ f) where
  toIsEmbedding := isEmbedding_realPoints_closedImmersion f
  isClosed_range := isClosed_range_realPoints_closedImmersion f

section Subgroups

variable (A : Grp (Over (Spec (.of ℝ)))) (P : Subobject A)

local instance : GrpObj (A.X.left.asOver (Spec (.of ℝ))) := by
  change GrpObj A.X
  exact A.grp

local instance : GrpObj ((P : Grp (Over (Spec (.of ℝ)))).X.left.asOver (Spec (.of ℝ))) := by
  change GrpObj (P : Grp (Over (Spec (.of ℝ)))).X
  exact (P : Grp (Over (Spec (.of ℝ)))).grp

local instance : TopologicalSpace (specOver ℝ ℝ ⟶ A.X) :=
  realPointsTopology A.X.left

set_option backward.isDefEq.respectTransparency false in
/-- The real points of an actual closed subgroup scheme form a closed subgroup
of the existing real-points group with the regular-function topology.

Blueprint: affine_group_schemes.real_points_closed_immersion
-/
theorem isClosed_subgroupSchemeRealPoints [IsAffine A.X.left]
    (hP : IsClosedSubgroupScheme A P) :
    IsClosed (subgroupSchemePoints A P (specOver ℝ ℝ) :
      Set (specOver ℝ ℝ ⟶ A.X)) := by
  have : IsClosedImmersion P.arrow.hom.hom.left := hP
  exact isClosed_range_realPoints_closedImmersion P.arrow.hom.hom

end Subgroups

end Langlands.AlgebraicGeometry
