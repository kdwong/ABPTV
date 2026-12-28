import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Basic

/-! # Isomorphisms of finite-dimensional group representations -/

noncomputable section
open CategoryTheory
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

/-- An isomorphism of finite-dimensional representations intertwines their actions. -/
def representationEquivOfFDRepIso {D : Type*} [Group D] {π σ : FDRep ℂ D}
    (e : π ≅ σ) : Representation.Equiv π.ρ σ.ρ := by
  let l := FDRep.isoToLinearEquiv e
  refine Representation.Equiv.mk l (fun g ↦ LinearMap.ext fun v ↦ ?_)
  rw [FDRep.Iso.conj_ρ e g]
  change l (π.ρ g v) = l (π.ρ g (l.symm (l v)))
  rw [l.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- An intertwining linear equivalence gives an isomorphism of finite-dimensional representations. -/
def fdRepIsoOfRepresentationEquiv {D : Type*} [Group D] {π σ : FDRep ℂ D}
    (e : Representation.Equiv π.ρ σ.ρ) : π ≅ σ := by
  refine Action.mkIso e.toLinearEquiv.toFGModuleCatIso (fun g ↦ ?_)
  ext v
  exact e.toIntertwiningMap.isIntertwining π.ρ σ.ρ g v

end Langlands.RealCoveringGroups
