import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitsAlgebraDifferential
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite matrix coordinates for the original smooth representation

The original vector space, group action, and actual orbit differential
are retained through the existing finite-basis equivalence. Matrix traces
are proved to be the traces of those original operators.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalMatrixRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Construct smooth finite matrices for the original representation,
retaining its point action, actual orbit differential, original traces
and real central scalar identities in the original finite basis.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_smooth_matrix_realizing_original_finite_representation
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [T2Space G]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    let n := Module.finrank ℂ V
    let e := (Module.finBasis ℂ V).equivFun
    ∃ (R : G →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (hR : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ R),
      (∀ g v, e (ρ g v) = (R g : Matrix (Fin n) (Fin n) ℂ) *ᵥ e v) ∧
      (∀ X v, e (finiteRepresentationDifferential hV ρ hρ X v) =
        LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X) *ᵥ e v) ∧
      (∀ X, Matrix.trace (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X)) =
        LinearMap.trace ℂ V (finiteRepresentationDifferential hV ρ hρ X)) ∧
      ∀ X r, finiteRepresentationDifferential hV ρ hρ X =
        (r : ℂ) • (1 : Module.End ℂ V) →
        LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X) =
          (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let := hV
  dsimp only
  let n := Module.finrank ℂ V
  let F := Fin n → ℂ
  let M := Matrix (Fin n) (Fin n) ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  obtain ⟨R₀, hR₀, hact₀, hdiff₀⟩ :=
    exists_smooth_units_realizing_finiteRepresentationDifferential hV ρ hρ
  let C : (F →L[ℂ] F) ≃ₐ[ℂ] M :=
    (Module.End.toContinuousLinearMap F).symm.trans LinearMap.toMatrixAlgEquiv'
  let u := Units.map C.toMonoidHom
  obtain ⟨hu, hdu⟩ := contMDiff_units_map_and_differential (C.toAlgHom.restrictScalars ℝ)
  let R := u.comp R₀
  have hR : ContMDiff I 𝓘(ℝ, M) ∞ R := hu.comp hR₀
  have hD (X : GroupLieAlgebra I G) :
      LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X) =
        C (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R₀ hR₀ X)) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, M)) (u.comp R₀) X) = _
    rw [LieGroups.homLieDifferential_comp R₀ u hR₀ hu]
    exact hdu _
  have hact (g : G) (v : V) : e (ρ g v) = (R g : M) *ᵥ e v := by
    change e (ρ g v) =
      LinearMap.toMatrix' (R₀ g : F →L[ℂ] F).toLinearMap *ᵥ e v
    rw [LinearMap.toMatrix'_mulVec]
    exact hact₀ g v
  have hdiff (X : GroupLieAlgebra I G) (v : V) :
      e (finiteRepresentationDifferential hV ρ hρ X v) =
        LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X) *ᵥ e v := by
    rw [hD]
    change e (finiteRepresentationDifferential hV ρ hρ X v) =
      LinearMap.toMatrix' (smoothRepresentationLieHom R₀ hR₀ X) *ᵥ e v
    rw [LinearMap.toMatrix'_mulVec]
    exact hdiff₀ X v
  have hconj (X : GroupLieAlgebra I G) : Matrix.toLin'
      (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X)) =
        e.conj (finiteRepresentationDifferential hV ρ hρ X) := by
    apply LinearMap.ext
    intro w
    change LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X) *ᵥ w =
      e (finiteRepresentationDifferential hV ρ hρ X (e.symm w))
    have h := hdiff X (e.symm w)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  refine ⟨R, hR, hact, hdiff, ?_, ?_⟩
  · intro X
    rw [← Matrix.trace_toLin'_eq, hconj]
    exact LinearMap.trace_conj' _ e
  · intro X r hr
    apply (Matrix.toLinAlgEquiv' : M ≃ₐ[ℂ] Module.End ℂ F).injective
    change Matrix.toLin' (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom R hR X)) =
      Matrix.toLin' (r • (1 : M))
    rw [hconj, hr, map_smul, map_smul, Matrix.toLin'_one]
    apply congrArg (fun A : Module.End ℂ F ↦ r • A)
    apply LinearMap.ext
    intro w
    exact e.apply_symm_apply w

end Langlands.RealCoveringGroups
