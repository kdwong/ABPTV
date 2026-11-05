import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LieGroups.GraphIntegrationLocalDiffeomorph
import LieGroups.CoveringGroup

/-!
# Orbit differentials of smooth homomorphisms into units

Evaluation of a smooth homomorphism into the group of invertible endomorphisms
gives a smooth representation. Its orbit differential is obtained by evaluation
of the Lie algebra homomorphism in the endomorphism algebra.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H G V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [T2Space G] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance finiteUnitsMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance finiteUnitsComplete : CompleteSpace F := FiniteDimensional.complete ℂ F

/-- A smooth homomorphism into the units of the continuous endomorphism
algebra induces a smooth action on the original space, and the orbit
differential agrees with the Lie algebra differential in these coordinates.

Blueprint: unitary_shimura.finite_representation_graph_integration
-/
theorem exists_smoothFiniteRepresentation_of_units
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F) (R : G →* (F →L[ℂ] F)ˣ)
    (hR : ContMDiff I 𝓘(ℝ, F →L[ℂ] F) ∞ R) :
    ∃ (μ : Representation ℂ G V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ),
      (∀ g v, e (μ g v) = (R g : F →L[ℂ] F) (e v)) ∧
      ∀ X v, e (finiteRepresentationDifferential hV μ hμ X v) =
        smoothRepresentationLieHom R hR X (e v) := by
  let A := F →L[ℂ] F
  let μ : Representation ℂ G V := (e.symm.conjAlgEquiv ℂ).toMonoidHom.comp
    ((Module.End.toContinuousLinearMap F).symm.toMonoidHom.comp ((Units.coeHom A).comp R))
  have hact (g : G) (v : V) : e (μ g v) = (R g : A) (e v) := by
    change e (e.symm ((R g : A) (e.symm.symm v))) = _
    rw [e.apply_symm_apply, LinearEquiv.symm_symm]
  let eval (v : V) : A →L[ℝ] F := (ContinuousLinearMap.apply ℂ F (e v)).restrictScalars ℝ
  have hval : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (Units.val : Aˣ → A) := Units.contMDiff_val
  have hRV : ContMDiff I 𝓘(ℝ, A) ∞ (Units.val ∘ R) := hval.comp hR
  have heval (v : V) : (fun g ↦ e (μ g v)) = eval v ∘ Units.val ∘ R := funext fun g ↦ hact g v
  have hμ : IsSmoothFiniteRepresentation (I := I) hV μ :=
    (isSmoothFiniteRepresentation_iff_contMDiff hV μ e).mpr fun v ↦ by
      rw [heval]
      exact (eval v).contMDiff.comp hRV
  refine ⟨μ, hμ, hact, fun X v ↦ ?_⟩
  rw [finiteRepresentationDifferential_apply, finiteOrbitDerivative_map hV μ e hμ, heval,
    mfderiv_comp (1 : G) (eval v).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      (hRV.mdifferentiableAt (by simp)),
    (eval v).hasFDerivAt.hasMFDerivAt.mfderiv]
  change eval v (mfderiv I 𝓘(ℝ, A) (Units.val ∘ R) 1 X) = _
  rw [mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, A)) (I'' := 𝓘(ℝ, A)) (f := R)
      (g := Units.val) (1 : G) (hval.mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp)), map_one,
    ← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
  rfl

attribute [local instance] LieRing.ofAssociativeRing

local instance finiteUnitsRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

local instance finiteUnitsEndFiniteDimensional : FiniteDimensional ℝ (F →L[ℂ] F) :=
  FiniteDimensional.trans ℝ ℂ (F →L[ℂ] F)

set_option maxHeartbeats 1000000 in
/-- For a connected source group, the second projection of the integrated
graph realizes the given infinitesimal action on a connected covering group.

Blueprint: unitary_shimura.finite_representation_graph_integration
-/
theorem exists_smoothFiniteRepresentation_on_graph [ConnectedSpace G]
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (D : GroupLieAlgebra I G →ₗ⁅ℝ⁆ Module.End ℂ V) :
    let d := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
      (complexContinuousEndLieEquiv.symm.toLieHom.comp
        (((e.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D))
    ∃ A : LieGroups.LieHomomorphismGraphIntegration d,
      let J := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d))
      ∃ (μ : Representation ℂ A.Carrier V) (hμ : IsSmoothFiniteRepresentation (I := J) hV μ),
        IsCoveringMap (A.sourceHom : A.Carrier → G) ∧
        (∀ x v, e (μ x v) = (A.targetHom x : F →L[ℂ] F) (e v)) ∧
        ∀ X, finiteRepresentationDifferential hV μ hμ X =
          D (LieGroups.homLieDifferential (I := J) (J := I) A.sourceHom X) := by
  intro d
  obtain ⟨A⟩ := LieGroups.nonempty_lieHomomorphismGraphIntegration d
  refine ⟨A, ?_⟩
  intro J
  obtain ⟨μ, hμ, hact, hdiff⟩ := exists_smoothFiniteRepresentation_of_units (I := J)
    hV e A.targetHom A.contMDiff_targetHom
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup (I := J) (n := ∞)
  have hq := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph A.sourceHom
    A.isLocalDiffeomorph_sourceHom.isLocalHomeomorph A.sourceHom_surjective
  refine ⟨μ, hμ, hq, hact, fun X ↦ ?_⟩
  ext v
  apply e.injective
  rw [hdiff, smoothRepresentationLieHom, LieHom.comp_apply, LieHom.comp_apply,
    LieGroups.homLieHom_apply, A.differential_relation]
  simp only [d, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
  change e (D (LieGroups.homLieDifferential (I := J) (J := I) A.sourceHom X) (e.symm (e v))) = _
  rw [e.symm_apply_apply]

end Langlands.RealCoveringGroups
