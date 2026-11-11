import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCentralInfinitesimalScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-!
# Real scalars on the original central subrepresentation differentials

The actual injection into the original ambient Hermitian representation
proves reality of the scalar. No new norm or Hermitian structure is
chosen on the original irreducible algebraic summand.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalCentralSubrepresentationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An original irreducible smooth subrepresentation has real central
infinitesimal scalars whenever the corresponding actual ambient operator
is Hermitian symmetric.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_scalar_original_central_subrepresentation
    {E H G V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [Nontrivial W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    [Representation.IsIrreducible τ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (j : W →ₗ[ℂ] V) (hj : Function.Injective j)
    (hinter : ∀ g w, j (τ g w) = ρ g (j w))
    (Z : GroupLieAlgebra I G) (hZ : Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G))
    (hs : (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric) :
    ∃ r : ℝ, finiteRepresentationDifferential hW τ hτ Z =
      (r : ℂ) • (1 : Module.End ℂ W) := by
  let := hW
  let σ := finiteRepresentationLieHom hW τ hτ
  let d := complexifiedFiniteRepresentationLieHom hW τ hτ
  have hd (z : ℂ) (X : GroupLieAlgebra I G) (w : W) :
      d (z ⊗ₜ[ℝ] X) w = z • σ X w := by
    have h := congrArg (fun A : Module.End ℂ W ↦ A w)
      (complexifiedFiniteRepresentationDifferential_tmul hW τ hτ z X)
    change d (z ⊗ₜ[ℝ] X) w = z • σ X w at h
    exact h
  have hirr := isIrreducible_complexifiedFiniteRepresentation hW τ hτ
  obtain ⟨c, hc⟩ := exists_scalar_central_action_of_irreducible_complexification
    σ d hd hirr Z hZ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hjw : j w ≠ 0 := fun hz ↦ hw (hj (hz.trans (map_zero j).symm))
  have hoperator : finiteRepresentationDifferential hV ρ hρ Z (j w) = c • j w := by
    rw [← finiteRepresentationDifferential_natural_of_intertwining
      hV hW ρ τ hρ hτ j hinter Z w]
    change j (σ Z w) = _
    rw [hc, LinearMap.smul_apply, Module.End.one_apply, map_smul]
  have he := hs (j w) (j w)
  rw [hoperator] at he
  simp only [inner_smul_left, inner_smul_right] at he
  have hinner : inner ℂ (j w) (j w) ≠ 0 := by
    intro hz
    exact hjw ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)
  have hreal : star c = c := mul_right_cancel₀ hinner he
  have hre : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hreal
  refine ⟨c.re, ?_⟩
  change σ Z = _
  rw [hre]
  exact hc

end Langlands.RealCoveringGroups
