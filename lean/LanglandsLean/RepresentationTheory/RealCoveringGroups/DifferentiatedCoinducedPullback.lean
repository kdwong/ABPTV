import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinducedPullback

/-!
# Differentiation of the original induced pullback

The literal induced-function pullback intertwines differentiated right
translation through the actual differential of the original homomorphism.
-/

noncomputable section

open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance coinducedPullbackRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem rightTranslationDerivative_comp_hom
    {Ehat Hhat E H Ghat G V : Type*}
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [TopologicalSpace Hhat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Ghat →* G) (hps : ContMDiff Ihat I ∞ p)
    (f : G → V) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (X : GroupLieAlgebra Ihat Ghat) (x : Ghat) :
    rightTranslationDerivative Ihat X (f ∘ p) x =
      rightTranslationDerivative I
        (LieGroups.homLieDifferential (I := Ihat) (J := I) p X) f (p x) := by
  have hcomp : (fun t : Ghat ↦ f (p (x * t))) =
      (fun t : G ↦ f (p x * t)) ∘ p := by
    funext t
    rw [map_mul]
    rfl
  have hF : ContMDiff I 𝓘(ℝ, V) ∞ (fun t : G ↦ f (p x * t)) :=
    hf.comp contMDiff_mul_left
  unfold rightTranslationDerivative
  change mvfderiv Ihat (fun t : Ghat ↦ f (p (x * t))) 1 X = _
  rw [hcomp]
  exact mfderiv_comp_apply_of_eq (1 : Ghat)
    (hF.mdifferentiableAt (x := (1 : G)) (by simp))
    (hps.mdifferentiableAt (by simp)) p.map_one X

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The original smooth finite induced pullback intertwines the actual
complexified infinitesimal actions through the original homomorphism
differential. The underlying equivalence remains literal function pullback.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_differentiatedInduction_of_surjective_localDiffeomorph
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
    (σ : Representation ℂ B V) :
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let Q := smoothFiniteCoinducedSubrepresentation Ihat (K.comap p).subtype
      (B.comap p).subtype (σ.comp (p.subgroupComap B))
    let d := LieGroups.homLieDifferential (I := Ihat) (J := I) p
    ∃ e : Representation.Equiv (P.toRepresentation.comp (p.subgroupComap K)) Q.toRepresentation,
      (∀ f x, (e f).val.val x = f.val.val (p x)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra Ihat Ghat) f,
        e (differentiatedInducedAction (I := I) K.subtype B.subtype σ
          (TensorProduct.map LinearMap.id d.toLinearMap X) f) =
        differentiatedInducedAction (I := Ihat) (K.comap p).subtype (B.comap p).subtype
          (σ.comp (p.subgroupComap B)) X (e f) := by
  dsimp only
  obtain ⟨e, he⟩ := exists_equiv_smoothFiniteCoinduced_of_surjective_localDiffeomorph
    Ihat I p hp hd B K σ
  refine ⟨e, he, ?_⟩
  intro X f
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext x
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [he _ x, differentiatedInducedAction_tmul_apply,
      differentiatedInducedAction_tmul_apply]
    have hfun : (e f).val.val = f.val.val ∘ p := funext (he f)
    rw [hfun, rightTranslationDerivative_comp_hom Ihat I p hd.contMDiff
      f.val.val f.property.1 X x]
    rfl

end Langlands.RealCoveringGroups
