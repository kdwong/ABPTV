import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Smooth locally finite representations

The home node is `unitary_shimura.smooth_locally_finite`, in
`RepresentationTheory.RealCoveringGroups`.

## Conversion glossary

An auxiliary norm on each finite-dimensional invariant subspace is induced
along Mathlib's finite-basis equivalence. The existing addition and scalar
actions are retained. This norm realizes the canonical finite-dimensional
module topology. The public predicates concern actual invariant subspaces,
not their coordinate spaces, and impose no topology on the full representation.
The real scalar action is the usual restriction of complex scalars.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

-- Deliberately unmarked: this is the ordinary restriction of complex scalars.
/-- The real scalar action obtained by restriction of complex scalars. -/
abbrev canonicalComplexRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

attribute [local instance] canonicalComplexRealModule

-- Deliberately unmarked: this is the scalar tower for that same restriction.
/-- Compatibility of the restricted real action with complex scalar multiplication. -/
abbrev canonicalComplexScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

open scoped Manifold ContDiff

private abbrev finiteNorm (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] : NormedAddCommGroup W :=
  NormedAddCommGroup.induced W (Fin (Module.finrank ℂ W) → ℂ)
    (Module.finBasis ℂ W).equivFun.toAddMonoidHom
    (Module.finBasis ℂ W).equivFun.injective

private abbrev finiteNormedSpace (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] :
    @NormedSpace ℂ W _ (finiteNorm W).toSeminormedAddCommGroup :=
  NormedSpace.induced ℂ W (Fin (Module.finrank ℂ W) → ℂ)
    (Module.finBasis ℂ W).equivFun.toLinearMap

private abbrev finiteRealNormedSpace (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W] :
    @NormedSpace ℝ W _ (finiteNorm W).toSeminormedAddCommGroup := by
  letI := finiteNorm W
  letI := finiteNormedSpace W
  exact { ‹Module ℝ W› with
    norm_smul_le := fun r v ↦ by
      have h := norm_smul_le (r : ℂ) v
      rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl, algebraMap_smul] at h
      simpa only [norm_algebraMap', Real.norm_eq_abs] using h }

section Smooth

variable {E H K W V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- Smoothness of every orbit map of a finite-dimensional representation,
using its canonical finite-dimensional manifold structure.

Blueprint: unitary_shimura.smooth_locally_finite
-/
def IsSmoothFiniteRepresentation (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K W) : Prop :=
  letI := hW
  letI := finiteNorm W
  letI := finiteNormedSpace W
  letI := finiteRealNormedSpace W
  ∀ v : W, ContMDiff I 𝓘(ℝ, W) ∞ (fun k : K ↦ ρ k v)

/-- Every vector belongs to a finite-dimensional invariant complex subspace.

Blueprint: unitary_shimura.smooth_locally_finite
-/
def IsLocallyFinite (ρ : Representation ℂ K V) : Prop :=
  ∀ v : V, ∃ S : Subrepresentation ρ,
    v ∈ S ∧ Module.Finite ℂ S.toSubmodule

/-- Every vector belongs to a finite-dimensional invariant subspace whose
restricted action is smooth.

Blueprint: unitary_shimura.smooth_locally_finite
-/
def IsSmoothLocallyFinite (ρ : Representation ℂ K V) : Prop :=
  ∀ v : V, ∃ S : Subrepresentation ρ, v ∈ S ∧
    ∃ hS : Module.Finite ℂ S.toSubmodule,
      IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation

/-- Compact multiplicity spaces are finite dimensional for every smooth
irreducible finite-dimensional representation.

Blueprint: unitary_shimura.smooth_locally_finite
-/
def IsAdmissible (ρ : Representation ℂ K V) : Prop :=
  ∀ τ : FDRep ℂ K,
    letI := Module.restrictScalars ℝ ℂ τ
    letI := IsScalarTower.restrictScalars ℝ ℂ τ
    IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ τ) τ.ρ →
      Representation.IsIrreducible τ.ρ →
        Module.Finite ℂ (Representation.IntertwiningMap τ.ρ ρ)

/-- Smooth local finiteness includes ordinary local finiteness.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem IsSmoothLocallyFinite.isLocallyFinite {ρ : Representation ℂ K V}
    (hρ : IsSmoothLocallyFinite (I := I) ρ) : IsLocallyFinite ρ := by
  intro v
  obtain ⟨S, hv, hS, _⟩ := hρ v
  exact ⟨S, hv, hS⟩

/-- The actual differential of a finite-dimensional orbit map at the identity.
Its value belongs to the actual invariant subspace, not to a coordinate space.

Blueprint: unitary_shimura.smooth_locally_finite
-/
def finiteOrbitDerivative (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K W) (v : W) (X : GroupLieAlgebra I K) : W :=
  letI := hW
  letI := finiteNorm W
  letI := finiteNormedSpace W
  letI := finiteRealNormedSpace W
  mfderiv I 𝓘(ℝ, W) (fun k : K ↦ ρ k v) (1 : K) X

/-- Smooth finite-dimensional orbit maps may be computed after any linear
identification with any finite-dimensional normed complex vector space.
In particular the smoothness predicate is independent of its auxiliary norm
and of its finite basis.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem isSmoothFiniteRepresentation_iff_contMDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Module.Finite ℂ F]
    (hW : Module.Finite ℂ W) (ρ : Representation ℂ K W) (e : W ≃ₗ[ℂ] F) :
    IsSmoothFiniteRepresentation (I := I) hW ρ ↔
      ∀ v : W, ContMDiff I 𝓘(ℝ, F) ∞ (fun k : K ↦ e (ρ k v)) := by
  let := hW
  let := finiteNorm W
  let := finiteNormedSpace W
  let := finiteRealNormedSpace W
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  letI : Module ℝ F := ‹NormedSpace ℝ F›.toModule
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let eR : W ≃L[ℝ] F := (e.restrictScalars ℝ).toContinuousLinearEquiv
  change (∀ v : W, ContMDiff I 𝓘(ℝ, W) ∞ (fun k : K ↦ ρ k v)) ↔ _
  constructor
  · intro hh v
    have hc := eR.toContinuousLinearMap.contMDiff.comp (hh v)
    change ContMDiff I 𝓘(ℝ, F) ∞ (fun k : K ↦ e (ρ k v)) at hc
    exact hc
  · intro hh v
    have hc := eR.symm.toContinuousLinearMap.contMDiff.comp (hh v)
    change ContMDiff I 𝓘(ℝ, W) ∞ (fun k : K ↦ e.symm (e (ρ k v))) at hc
    simpa only [LinearEquiv.symm_apply_apply] using hc

/-- The finite-dimensional orbit derivative agrees, under any complex linear
identification, with the actual manifold derivative in any compatible norm.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem finiteOrbitDerivative_map
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [Module.Finite ℂ F]
    (hW : Module.Finite ℂ W) (ρ : Representation ℂ K W) (e : W ≃ₗ[ℂ] F)
    (hρ : IsSmoothFiniteRepresentation (I := I) hW ρ)
    (v : W) (X : GroupLieAlgebra I K) :
    e (finiteOrbitDerivative (I := I) hW ρ v X) =
      mfderiv I 𝓘(ℝ, F) (fun k : K ↦ e (ρ k v)) 1 X := by
  let := hW
  let := finiteNorm W
  let := finiteNormedSpace W
  let := finiteRealNormedSpace W
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  letI : Module ℝ F := ‹NormedSpace ℝ F›.toModule
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let eR : W ≃L[ℝ] F := (e.restrictScalars ℝ).toContinuousLinearEquiv
  have hf : MDifferentiableAt I 𝓘(ℝ, W) (fun k : K ↦ ρ k v) 1 :=
    (hρ v).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, F) eR (ρ 1 v) :=
    (eR.toContinuousLinearMap.contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, F) eR (ρ 1 v) = eR.toContinuousLinearMap :=
    eR.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
  have hc := mfderiv_comp (I := I) (I' := 𝓘(ℝ, W)) (I'' := 𝓘(ℝ, F))
    (1 : K) he hf
  rw [hd] at hc
  have hv := congrArg (fun f : GroupLieAlgebra I K →L[ℝ] F ↦ f X) hc
  change mfderiv I 𝓘(ℝ, F) (fun k : K ↦ e (ρ k v)) 1 X =
    e (finiteOrbitDerivative (I := I) hW ρ v X) at hv
  exact hv.symm

end Smooth

/-- Smoothness in finite complex coordinates is independent of the
presentation of the restricted real scalar action.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem smoothFiniteRepresentation_change_realScalars
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    {m₁ m₂ : Module ℝ V} {t₁ : let _ := m₁; IsScalarTower ℝ ℂ V}
    {t₂ : let _ := m₂; IsScalarTower ℝ ℂ V}
    (h : @IsSmoothFiniteRepresentation E H K V _ _ _ I _ _ _ _ _ m₁ t₁ hV ρ) :
    @IsSmoothFiniteRepresentation E H K V _ _ _ I _ _ _ _ _ m₂ t₂ hV ρ := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have h' : ∀ v : V, ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ) ∞
      (fun k ↦ e (ρ k v)) := by
    let := m₁
    let := t₁
    exact (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp h
  let := m₂
  let := t₂
  exact (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mpr h'

/-- A representation equivalence preserves smoothness of the orbit maps
of a finite-dimensional representation.

Blueprint: unitary_shimura.smooth_locally_finite
-/
theorem isSmoothFiniteRepresentation_of_representationEquiv
    {U V E H L : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group L] [TopologicalSpace L] [ChartedSpace H L]
    [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {μ : Representation ℂ L U} {ν : Representation ℂ L V}
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ) (e : μ.Equiv ν) :
    IsSmoothFiniteRepresentation (I := I) inferInstance ν := by
  let b := (Module.finBasis ℂ U).equivFun
  apply (isSmoothFiniteRepresentation_iff_contMDiff _ ν (e.toLinearEquiv.symm.trans b)).mpr
  intro v
  have h := (isSmoothFiniteRepresentation_iff_contMDiff _ μ b).mp hμ (e.symm v)
  have he (g : L) : (e.toLinearEquiv.symm.trans b) (ν g v) = b (μ g (e.symm v)) := by
    change b (e.symm (ν g v)) = _
    exact congrArg b (e.symm.toIntertwiningMap.isIntertwining ν μ g v)
  simpa only [he] using h

end Langlands.RealCoveringGroups
