import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitFactorComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-! # The compact extension on the connected Levi factor source -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- An equivalence commuting with projection restricts to the inverse
images of the same base subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def coveringPreimageContinuousMulEquiv
    {G R E : Type*} [Group G] [Group R] [Group E]
    [TopologicalSpace R] [TopologicalSpace E]
    (p : R →* G) (q : E →* G) (e : R ≃ₜ* E) (he : ∀ x, q (e x) = p x)
    (S : Subgroup G) : S.comap p ≃ₜ* S.comap q where
  toFun x := ⟨e x, by change q (e x) ∈ S; rw [he]; exact x.property⟩
  invFun y := ⟨e.symm y, by
    change p (e.symm y) ∈ S
    rw [← he (e.symm y), e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : R))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : E))
  map_mul' x y := Subtype.ext (e.map_mul (x : R) (y : R))
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence with the connected prescribed factor cover is over
the original factor projection. The inverse image of its distinguished
involution maps to the distinguished involution of the ambient cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_connectedLeviFactor_equiv_over_projection
    {H G V W : Type*} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace V] [IsTopologicalGroup V]
    [TopologicalSpace W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (f : H →* G) (D : AlgebraicDoubleCover H W)
    (e : doubleCoverPullbackSubgroup C f ≃ₜ* W)
    (he : ∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x)
    (hz : e (doubleCoverPullback C f).z = D.z) :
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f)
    let p := (doubleCoverPullback C f).proj.comp R.subtype
    let g := (doubleCoverPullbackToTotal C f).comp R.subtype
    ∃ eR : R ≃ₜ* W, (∀ x, D.proj (eR x) = p x) ∧ g (eR.symm D.z) = C.z := by
  intro R p g
  obtain ⟨u, hu⟩ := exists_topologicalMulEquiv_connectedComponent_of_connected_equiv e
  have hval (y : W) : (u y : doubleCoverPullbackSubgroup C f) = e.symm y :=
    DFunLike.congr_fun hu y
  refine ⟨u.symm, ?_, ?_⟩
  · intro x
    have hx := hval (u.symm x)
    rw [u.apply_symm_apply] at hx
    have heq : e (x : doubleCoverPullbackSubgroup C f) = u.symm x :=
      (congrArg e hx).trans (e.apply_symm_apply (u.symm x))
    exact (congrArg D.proj heq.symm).trans (he x)
  · change doubleCoverPullbackToTotal C f (u D.z : doubleCoverPullbackSubgroup C f) = C.z
    rw [hval, ← hz, e.symm_apply_apply]
    rfl

end Langlands.RealCoveringGroups
