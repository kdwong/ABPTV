import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedNormalizedStages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoinductionStages

/-!
# Parabolic evaluation for the actual differentiated principal series
-/

noncomputable section

open Representation
open scoped BigOperators Classical ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance principalStagesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The half-modular twist only requires the complementary root character
on the original Borel. The split logarithm is used on the two Borel
subgroups.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem normalizedInducingRepresentation_eq_leviTwist
    {B D M A V : Type*} [Group B] [Group D] [Group M] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℂ V]
    (q : B →* D) (m : D →* M) (logD : D →* Multiplicative A)
    (δ : Representation ℂ M V) (s t : Finset (A →ₗ[ℝ] ℝ)) (hst : Disjoint s t)
    (ν : A →ₗ[ℝ] ℂ) (χ : B →* ℂˣ)
    (hχ : ∀ b, (χ b : ℂ) = Complex.exp (((1 / 2 : ℝ) •
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α)) (logD (q b)).toAdd)) :
    normalizedInducingRepresentation (m.comp q) (logD.comp q) δ (s ∪ t) ν =
      scalarCharacterTwist χ ((normalizedInducingRepresentation m logD δ s ν).comp q) := by
  have hχ' : χ = (splitExponentialCharacter logD ((1 / 2 : ℝ) •
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α))).comp q := by
    apply MonoidHom.ext
    intro b
    apply Units.ext
    exact hχ b
  rw [normalizedInducingRepresentation_union q (m.comp q) logD δ s t hst ν, hχ'] <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- In a comparison in stages the normalized Levi differential agrees
with the original parabolic derivatives at every compact Levi point.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem originalNormalizedPrincipalStages_parabolic_evaluation_at_compact
    {P EP HP L EL HL G EG HG K V : Type*}
    [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
    [FiniteDimensional ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [ChartedSpace HL L] [LieGroup IL ∞ L]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    [ChartedSpace HG G] [LieGroup IG ∞ G] [Group K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    (j : P →* G) (hj : ContMDiff IP IG ∞ j) (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (hpₛ : Function.Surjective p) (i : K →* G)
    (D M : Subgroup L) (s : M →* P) (hs : ∀ k : M, p (s k) = (k : L))
    (hDM : ∀ l : L, ∃ d : D, ∃ k : M, (d : L) * (k : L) = l)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hχM : ∀ k : M, χ (s k) = 1)
    (σ : Representation ℂ D V) :
    let B := D.comap p
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let F := smoothFiniteCoinducedSubrepresentation IG i (j.comp B.subtype) σB
    let W := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let _ : AddCommGroup W.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV D.subtype σ) W.toSubmodule
    let δ := normalizedParabolicInducingLieAction p hp χ hχ
      (differentiatedInducedAction (I := IL) M.subtype D.subtype σ)
    ∀ (f : F.toSubmodule) (w : W.toSubmodule),
      (∀ k : M, f.val.val (j (s k)) = w.val.val k) →
      ∀ (Y : GroupLieAlgebra IP P) (k : M),
        ((differentiatedInducedAction (I := IG) i (j.comp B.subtype) σB
            (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IG) j Y) f).val.val) (j (s k)) =
          ((δ (1 ⊗ₜ[ℝ] Y) w).val.val) (k : L) := by
  intro B σB F W _ δ f w hmatch Y k
  have he := coinduced_normalized_stages_eval_of_compact_agreement
    p hpₛ j D M χ σ s hs hχM hDM f.val w.val hmatch
  have hrel (x : P) :
      f.val.val (j (s k) * j x) = (χ x : ℂ) • w.val.val (p (s k) * p x) := by
    have h := he (s k * x)
    rwa [map_mul j, map_mul χ, hχM k, one_mul, map_mul p] at h
  have hd := rightTranslationDerivative_normalized_stages_eval j hj p hp χ hχ
    (fun g ↦ f.val.val (j (s k) * g)) (fun l ↦ w.val.val (p (s k) * l))
    (f.property.1.comp contMDiff_mul_left) (w.property.1.comp contMDiff_mul_left) hrel Y
  rw [differentiatedInducedAction_tmul_apply, one_smul]
  change _ = (normalizedParabolicInducingLieAction p hp χ hχ
    (differentiatedInducedAction (I := IL) M.subtype D.subtype σ) (1 ⊗ₜ[ℝ] Y) w).val.val (k : L)
  rw [normalizedParabolicInducingLieAction_real_apply]
  change _ =
    ((differentiatedInducedAction (I := IL) M.subtype D.subtype σ
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IL) p Y) w).val.val) (k : L) +
      scalarCharacterLieDifferential χ hχ Y • w.val.val (k : L)
  rw [differentiatedInducedAction_tmul_apply, one_smul]
  simpa only [rightTranslationDerivative, one_mul, mul_one, hs k] using hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- If the compact values in a comparison in stages agree, then the
original differentiated action and the normalized Levi action have the
same evaluation at the identity along the actual parabolic directions.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem originalNormalizedPrincipalStages_parabolic_evaluation
    {P EP HP L EL HL G EG HG K V : Type*}
    [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
    [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
    [FiniteDimensional ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [ChartedSpace HL L] [LieGroup IL ∞ L]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    [ChartedSpace HG G] [LieGroup IG ∞ G] [Group K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V]
    (j : P →* G) (hj : ContMDiff IP IG ∞ j) (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (hpₛ : Function.Surjective p) (i : K →* G)
    (D M : Subgroup L) (s : M →* P) (hs : ∀ k : M, p (s k) = (k : L))
    (hDM : ∀ l : L, ∃ d : D, ∃ k : M, (d : L) * (k : L) = l)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (hχM : ∀ k : M, χ (s k) = 1)
    (σ : Representation ℂ D V) :
    let B := D.comap p
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let F := smoothFiniteCoinducedSubrepresentation IG i (j.comp B.subtype) σB
    let W := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let _ : AddCommGroup W.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV D.subtype σ) W.toSubmodule
    let δ := normalizedParabolicInducingLieAction p hp χ hχ
      (differentiatedInducedAction (I := IL) M.subtype D.subtype σ)
    ∀ (f : F.toSubmodule) (w : W.toSubmodule),
      (∀ k : M, f.val.val (j (s k)) = w.val.val k) →
      ∀ Y : GroupLieAlgebra IP P,
        ((differentiatedInducedAction (I := IG) i (j.comp B.subtype) σB
            (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IG) j Y) f).val.val) 1 =
          ((δ (1 ⊗ₜ[ℝ] Y) w).val.val) 1 := by
  intro B σB F W _ δ f w hmatch Y
  have he := originalNormalizedPrincipalStages_parabolic_evaluation_at_compact j hj p hp hpₛ i
    D M s hs hDM χ hχ hχM σ f w hmatch Y (1 : M)
  simpa only [map_one, OneMemClass.coe_one] using he

end Langlands.RealCoveringGroups
