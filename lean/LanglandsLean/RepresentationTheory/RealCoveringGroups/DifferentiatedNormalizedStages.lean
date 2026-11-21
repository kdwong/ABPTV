import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction

/-!
# Parabolic evaluation of the differentiated comparison in stages
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizedStagesRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {P EP HP L EL HL G EG HG V : Type*}
  [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

omit [Group P] [CompleteSpace EP] [LieGroup IP ∞ P] in
set_option backward.isDefEq.respectTransparency false in
private theorem mvfderiv_complex_smul (a : P → ℂ) (b : P → V) (x : P)
    (ha : MDifferentiableAt IP 𝓘(ℝ, ℂ) a x) (hb : MDifferentiableAt IP 𝓘(ℝ, V) b x)
    (Y : TangentSpace IP x) :
    mvfderiv IP (fun y ↦ a y • b y) x Y =
      a x • mvfderiv IP b x Y + mvfderiv IP a x Y • b x := by
  let m : ℂ × V → V := fun z ↦ z.1 • z.2
  let c : P → ℂ × V := fun y ↦ (a y, b y)
  have hm : IsBoundedBilinearMap ℝ m := isBoundedBilinearMap_smul
  have hsm := hm.hasFDerivAt (c x)
  have hc : MDifferentiableAt IP 𝓘(ℝ, ℂ × V) c x := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ha.prodMk hb
  have hdc : mvfderiv IP c x Y = (mvfderiv IP a x Y, mvfderiv IP b x Y) := by
    simp only [mvfderiv_apply_eq_mfderiv_apply]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMk ha hb]
    rfl
  change mvfderiv IP (m ∘ c) x Y = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hsm.differentiableAt hc Y,
    hsm.fderiv, hdc, IsBoundedBilinearMap.deriv_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem mvfderiv_scalarCharacter_apply
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (Y : GroupLieAlgebra IP P) :
    mvfderiv IP (fun p ↦ ((χ p : ℂˣ) : ℂ)) (1 : P) Y = scalarCharacterLieDifferential χ hχ Y := by
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Units.val : ℂˣ → ℂ) :=
    Units.contMDiff_val (𝕜 := ℝ) (n := ∞)
  change mvfderiv IP (Units.val ∘ χ) (1 : P) Y = _
  rw [mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp_apply_of_eq (I := IP) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (1 : P)
      (hv.mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp)) χ.map_one Y,
    ← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val]
  rfl

omit [LieGroup IL ∞ L] [LieGroup IG ∞ G] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- At the identity, differentiation along the parabolic gives the Levi
differential and the scalar derivative of the normalizing character.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem rightTranslationDerivative_normalized_stages_eval
    (j : P →* G) (hj : ContMDiff IP IG ∞ j) (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (f : G → V) (w : L → V) (hf : ContMDiff IG 𝓘(ℝ, V) ∞ f)
    (hw : ContMDiff IL 𝓘(ℝ, V) ∞ w)
    (h : ∀ y, f (j y) = (χ y : ℂ) • w (p y)) (Y : GroupLieAlgebra IP P) :
    rightTranslationDerivative IG (LieGroups.homLieDifferential (I := IP) (J := IG) j Y) f 1 =
      rightTranslationDerivative IL (LieGroups.homLieDifferential (I := IP) (J := IL) p Y) w 1 +
        scalarCharacterLieDifferential χ hχ Y • w 1 := by
  have hχv : ContMDiff IP 𝓘(ℝ, ℂ) ∞ (fun y ↦ (χ y : ℂ)) :=
    (Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).comp hχ
  have hjd : mvfderiv IP (f ∘ j) 1 Y = mvfderiv IG f 1
      (LieGroups.homLieDifferential (I := IP) (J := IG) j Y) := by
    simp only [mvfderiv_apply_eq_mfderiv_apply, LieGroups.homLieDifferential]
    exact mfderiv_comp_apply_of_eq (I := IP) (I' := IG) (I'' := 𝓘(ℝ, V)) (1 : P)
      (hf.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) j.map_one Y
  have hpd : mvfderiv IP (w ∘ p) 1 Y = mvfderiv IL w 1
      (LieGroups.homLieDifferential (I := IP) (J := IL) p Y) := by
    simp only [mvfderiv_apply_eq_mfderiv_apply, LieGroups.homLieDifferential]
    exact mfderiv_comp_apply_of_eq (I := IP) (I' := IL) (I'' := 𝓘(ℝ, V)) (1 : P)
      (hw.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)) p.map_one Y
  simp only [rightTranslationDerivative, one_mul]
  rw [← hjd, ← hpd, show f ∘ j = (fun y ↦ (χ y : ℂ) • (w ∘ p) y) from funext h]
  rw [mvfderiv_complex_smul _ (w ∘ p) 1 (hχv.mdifferentiableAt (by simp))
    ((hw.comp hp).mdifferentiableAt (by simp)) Y, mvfderiv_scalarCharacter_apply χ hχ]
  simp only [map_one, Units.val_one, one_smul, Function.comp_apply]

end Langlands.RealCoveringGroups
