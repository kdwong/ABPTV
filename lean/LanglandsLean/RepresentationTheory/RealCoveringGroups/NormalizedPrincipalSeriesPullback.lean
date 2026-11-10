import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedCoinducedPullback

/-!
# Pullback of the original normalized principal series

The actual Cartan maps identify the normalized inducing actions. The
literal smooth finite induced pullback therefore compares the original
normalized principal series and their actual infinitesimal actions.

`Multiplicative A` writes an additive split logarithm as a group homomorphism.
-/

noncomputable section

open scoped Classical ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance normalizedPullbackRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_equiv_differentiatedInduction_of_inducing_eq
    {Ehat Hhat E H Ghat G V : Type*}
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (p : Ghat →* G) (hp : Function.Surjective p)
    (hd : IsLocalDiffeomorph Ihat I ∞ p) (B K : Subgroup G)
    (σ : Representation ℂ B V) (τ : Representation ℂ (B.comap p) V)
    (hτ : σ.comp (p.subgroupComap B) = τ) :
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let Q := smoothFiniteCoinducedSubrepresentation Ihat (K.comap p).subtype
      (B.comap p).subtype τ
    let d := LieGroups.homLieDifferential (I := Ihat) (J := I) p
    ∃ e : Representation.Equiv (P.toRepresentation.comp (p.subgroupComap K)) Q.toRepresentation,
      (∀ f x, (e f).val.val x = f.val.val (p x)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) f,
        e (differentiatedInducedAction (I := I) K.subtype B.subtype σ
          (TensorProduct.map LinearMap.id d.toLinearMap X) f) =
        differentiatedInducedAction (I := Ihat) (K.comap p).subtype (B.comap p).subtype
          τ X (e f) := by
  subst τ
  exact exists_equiv_differentiatedInduction_of_surjective_localDiffeomorph
    Ihat I p hp hd B K σ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Pullback identifies the original normalized principal series for the
commuting actual Cartan maps, with the pulled-back positive roots and
parameter. It intertwines their actual complexified infinitesimal actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_normalizedPrincipalSeries_pullback_of_cartan_maps
    {Ehat Hhat E H Ghat G Mhat M Ahat A V : Type*}
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat] [TopologicalSpace Hhat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [Group Mhat] [Group M] [AddCommGroup Ahat] [Module ℝ Ahat]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (p : Ghat →* G) (hp : Function.Surjective p)
    (hd : IsLocalDiffeomorph Ihat I ∞ p) (B K : Subgroup G)
    (pM : Mhat →* M) (mhat : B.comap p →* Mhat) (m : B →* M)
    (loghat : B.comap p →* Multiplicative Ahat) (logA : B →* Multiplicative A)
    (eA : Ahat ≃ₗ[ℝ] A)
    (hm : ∀ b, pM (mhat b) = m (p.subgroupComap B b))
    (hlog : ∀ b, eA (loghat b).toAdd = (logA (p.subgroupComap B b)).toAdd)
    (δ : Representation ℂ M V) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) :
    let positiveRootsHat := positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)
    let νhat := ν.comp eA.toLinearMap
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let Q := normalizedPrincipalSeries Ihat (B.comap p) (K.comap p) mhat loghat
      (δ.comp pM) positiveRootsHat νhat
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    let d := LieGroups.homLieDifferential (I := Ihat) (J := I) p
    ∃ e : Representation.Equiv (P.toRepresentation.comp (p.subgroupComap K)) Q.toRepresentation,
      (∀ f x, (e f).val.val x = f.val.val (p x)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) (f : P.toSubmodule),
        e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν
          (TensorProduct.map LinearMap.id d.toLinearMap X) f) =
        normalizedPrincipalSeriesLieAction Ihat (B.comap p) (K.comap p) mhat loghat
          (δ.comp pM) positiveRootsHat νhat X (e f) := by
  have hσ := normalizedInducingRepresentation_comp_eq_of_cartan_maps
    (p.subgroupComap B) pM mhat m loghat logA eA hm hlog δ positiveRoots ν
  dsimp only [normalizedPrincipalSeries, normalizedPrincipalSeriesLieAction]
  have h := exists_equiv_differentiatedInduction_of_inducing_eq Ihat I p hp hd B K
    (normalizedInducingRepresentation m logA δ positiveRoots ν)
    (normalizedInducingRepresentation mhat loghat (δ.comp pM)
      (positiveRoots.image (fun α ↦ α.comp eA.toLinearMap)) (ν.comp eA.toLinearMap)) (by
        run_tac Lean.Elab.Tactic.withMainContext do
          let hσ ← Lean.Meta.getLocalDeclFromUserName `hσ
          Lean.Elab.Tactic.closeMainGoal `exact hσ.toExpr)
  run_tac Lean.Elab.Tactic.withMainContext do
    let h ← Lean.Meta.getLocalDeclFromUserName `h
    Lean.Elab.Tactic.closeMainGoal `exact h.toExpr

end Langlands.RealCoveringGroups
