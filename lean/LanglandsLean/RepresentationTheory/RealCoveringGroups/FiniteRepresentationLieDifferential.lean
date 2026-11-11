import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteRepresentationUnits
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.Lie.BaseChange

/-!
# Lie brackets of the actual finite-dimensional orbit differential

Home node: `unitary_shimura.finite_representation_lie_differential`.
The underlying linear map remains `finiteRepresentationDifferential`.
Finite-dimensional coordinates identify it with the differential of the
original representation into the existing group of units.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance finiteRepresentationEndRealAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ K] [T2Space K] in
private theorem exists_smooth_units_of_finite_representation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    let F := Fin (Module.finrank ℂ V) → ℂ
    let e := (Module.finBasis ℂ V).equivFun
    ∃ (R : K →* (F →L[ℂ] F)ˣ),
      ContMDiff I 𝓘(ℝ, F →L[ℂ] F) ∞ R ∧
      ∀ g v, e (ρ g v) = (R g : F →L[ℂ] F) (e v) := by
  let := hV
  intro F e
  let A := F →L[ℂ] F
  let ν : Representation ℂ K F := (e.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  let R : K →* Aˣ :=
    ((Module.End.toContinuousLinearMap F).toMonoidHom.comp ν).toHomUnits
  have hRval (g : K) (w : F) : (R g : A) w = e (ρ g (e.symm w)) := rfl
  have hact (g : K) (v : V) : e (ρ g v) = (R g : A) (e v) := by
    rw [hRval, e.symm_apply_apply]
  have hs := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ
  let b := Module.finBasis ℂ F
  let L (i : Fin (Module.finrank ℂ F)) : F →L[ℂ] A :=
    ContinuousLinearMap.smulRightL ℂ F F (b.coord i).toContinuousLinearMap
  have hsum : (fun g : K ↦ (R g : A)) =
      fun g : K ↦ ∑ i, L i (e (ρ g (e.symm (b i)))) := by
    funext g
    apply ContinuousLinearMap.ext
    intro w
    simp only [sum_apply]
    change e (ρ g (e.symm w)) =
      ∑ i, b.repr w i • e (ρ g (e.symm (b i)))
    let T : F →ₗ[ℂ] F := (e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap
    change T w = ∑ i, b.repr w i • T (b i)
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
  have hRs : ContMDiff I 𝓘(ℝ, A) ∞ R := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    change ContMDiff I 𝓘(ℝ, A) ∞ (fun g : K ↦ (R g : A))
    rw [hsum]
    apply contMDiff_finsetSum
    intro i _
    exact ((L i).restrictScalars ℝ).contMDiff.comp (hs (e.symm (b i)))
  exact ⟨R, hRs, hact⟩

/-- The smooth unit-group realization retains both the original finite
representation and its actual orbit differential in a finite basis.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem exists_smooth_units_realizing_finiteRepresentationDifferential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    let F := Fin (Module.finrank ℂ V) → ℂ
    let e := (Module.finBasis ℂ V).equivFun
    ∃ (R : K →* (F →L[ℂ] F)ˣ) (hR : ContMDiff I 𝓘(ℝ, F →L[ℂ] F) ∞ R),
      (∀ g v, e (ρ g v) = (R g : F →L[ℂ] F) (e v)) ∧
      ∀ X v, e (finiteRepresentationDifferential hV ρ hρ X v) =
        smoothRepresentationLieHom R hR X (e v) := by
  let := hV
  intro F e
  obtain ⟨R, hR, hact⟩ := exists_smooth_units_of_finite_representation hV ρ hρ
  obtain ⟨μ, hμ, hμact, hdiff⟩ := exists_smoothFiniteRepresentation_of_units (I := I) hV e R hR
  have hμρ : μ = ρ := by
    ext g v
    apply e.injective
    rw [hμact, hact]
  subst μ
  exact ⟨R, hR, hact, hdiff⟩

/-- The existing actual orbit differential preserves the Lie bracket.

Blueprint: unitary_shimura.finite_representation_lie_differential
-/
theorem finiteRepresentationDifferential_map_lie
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (X Y : GroupLieAlgebra I K) :
    finiteRepresentationDifferential hV ρ hρ ⁅X, Y⁆ =
      ⁅finiteRepresentationDifferential hV ρ hρ X,
        finiteRepresentationDifferential hV ρ hρ Y⁆ := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨R, hR, hact⟩ := exists_smooth_units_of_finite_representation hV ρ hρ
  obtain ⟨μ, hμ, hμact, hdiff⟩ := exists_smoothFiniteRepresentation_of_units (I := I) hV e R hR
  have hμρ : μ = ρ := by
    ext g v
    apply e.injective
    rw [hμact, hact]
  subst μ
  have hd (U : GroupLieAlgebra I K) (v : V) :
      e (finiteRepresentationDifferential hV ρ hρ U v) =
        smoothRepresentationLieHom R hR U (e v) := hdiff U v
  ext v
  apply e.injective
  rw [hd, (smoothRepresentationLieHom R hR).map_lie]
  change
    smoothRepresentationLieHom R hR X (smoothRepresentationLieHom R hR Y (e v)) -
      smoothRepresentationLieHom R hR Y (smoothRepresentationLieHom R hR X (e v)) =
        e (finiteRepresentationDifferential hV ρ hρ X
          (finiteRepresentationDifferential hV ρ hρ Y v) -
            finiteRepresentationDifferential hV ρ hρ Y
              (finiteRepresentationDifferential hV ρ hρ X v))
  rw [map_sub, hd, hd, hd, hd]

/-- The existing complex-linear extension of the actual orbit differential
also preserves the Lie bracket.

Blueprint: unitary_shimura.finite_representation_lie_differential
-/
theorem complexifiedFiniteRepresentationDifferential_map_lie
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (z w : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
    complexifiedFiniteRepresentationDifferential hV ρ hρ ⁅z, w⁆ =
      ⁅complexifiedFiniteRepresentationDifferential hV ρ hρ z,
        complexifiedFiniteRepresentationDifferential hV ρ hρ w⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    induction w using TensorProduct.induction_on with
    | zero => rw [lie_zero (c ⊗ₜ[ℝ] X), map_zero, lie_zero]
    | tmul d Y =>
      simp [LieAlgebra.ExtendScalars.bracket_tmul,
        finiteRepresentationDifferential_map_lie, lie_smul, smul_lie, smul_smul, mul_comm c d]
    | add z w hz hw =>
      rw [lie_add (c ⊗ₜ[ℝ] X) z w, map_add, map_add, lie_add, hz, hw]
  | add z w hz hw => simp only [add_lie, map_add, hz, hw]

end Langlands.RealCoveringGroups
