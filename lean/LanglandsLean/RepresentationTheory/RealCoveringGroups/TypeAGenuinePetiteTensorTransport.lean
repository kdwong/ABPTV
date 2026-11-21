import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteWeylClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite

/-! # The equivalences used in the genuine type A tensor calculation -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

/-- The normalizer tensor with a trivial quotient factor recovers
the original normalizer representation. -/
def normalizerTensorTrivialEquiv {N F : Type*} [Group N] (D : Subgroup N) [D.Normal]
    [AddCommGroup F] [Module ℂ F] (μ : Representation ℂ N F) :
    Representation.Equiv
      (normalizerTensorRepresentation D μ (Representation.trivial ℂ (N ⧸ D) ℂ)) μ :=
  Representation.Equiv.mk (TensorProduct.lid ℂ F) (by
    intro g
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    change x • μ g v = μ g (x • v)
    exact (map_smul (μ g) x v).symm)

/-- Self-duality of the two-row module converts the tensor description
using its dual to that using the two-row module itself. -/
def typeATwoRowDualPullbackEquiv {n : ℕ} {Q S : Type*} [Group Q] [Group S]
    (k : ℕ) (u : Equiv.Perm (Fin (n + 1)) ≃* S) (w : Q ≃* Equiv.Perm (Fin (n + 1))) :
    Representation.Equiv ((typeATwoRowFDRep n k).ρ.comp w.toMonoidHom)
      ((Representation.dual ((typeATwoRowFDRep n k).ρ.comp u.symm.toMonoidHom)).comp
        (w.trans u).toMonoidHom) := by
  let ρ := (typeATwoRowFDRep n k).ρ
  let e := typeATwoRowFDRep_selfDual n k
  refine Representation.Equiv.mk e.toLinearEquiv fun g ↦ ?_
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining ρ (Representation.dual ρ) (w g) x) y
  change e (ρ (w g) x) y = e x (ρ ((w g)⁻¹) y) at h
  change e (ρ (w g) x) y = e x (ρ (u.symm ((u (w g))⁻¹)) y)
  rw [← map_inv u, u.symm_apply_apply]
  exact h

section Transport

variable {L H K N V W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] {I : ModelWithCorners ℝ L H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [Group N] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- A smooth compact representation may be realized on the specified
normalizer representation space by conjugating by the given equivalence. -/
theorem exists_smooth_compact_extension_of_normalizerEquiv
    (iN : N →* K) (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (μ : Representation ℂ K V) (hs : IsSmoothFiniteRepresentation (I := I) hV μ)
    (τ : Representation ℂ N W) (e : Representation.Equiv τ (μ.comp iN)) :
    ∃ (ν : Representation ℂ K W) (hsν : IsSmoothFiniteRepresentation (I := I) hW ν)
      (e' : Representation.Equiv ν μ), ν.comp iN = τ := by
  let ν : Representation ℂ K W := e.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp μ
  let e' : Representation.Equiv ν μ :=
    Representation.Equiv.mk e.toLinearEquiv (by
      intro g
      apply LinearMap.ext
      intro v
      change e (e.symm (μ g (e v))) = μ g (e v)
      rw [e.apply_symm_apply])
  let hsν := isSmoothFiniteRepresentation_of_representationEquiv (V := W) hs e'.symm
  refine ⟨ν, hsν, e', ?_⟩
  apply DFunLike.ext
  intro g
  apply LinearMap.ext
  intro v
  apply e.injective
  change e (e.symm (μ (iN g) (e v))) = e (τ g v)
  rw [e.apply_symm_apply]
  exact (e.toIntertwiningMap.isIntertwining _ _ g v).symm

end Transport

end Langlands.RealCoveringGroups
