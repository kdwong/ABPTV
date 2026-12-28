import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining

/-! # Parabolic intertwining integrals in the convention of right translation

The test index can range over the whole smooth contragredient of the inducing
representation. The values of vectors away from the compact subgroup need
not belong to the algebraic inducing module.
-/

noncomputable section

open MeasureTheory Representation

namespace Langlands.RealCoveringGroups

variable {D G Λ V W Z : Type*} [Monoid D] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ D V} {τ : Representation ℂ D W} {σ : Representation ℂ D Z}

/-- The scalar coefficients of T are the absolutely convergent integrals of
the translated coefficients against the indicated measure on the ambient group.
In parabolic induction this is Haar measure on the integration subgroup,
pushed forward by its inclusion.

Blueprint: unitary_shimura.parabolic_integrals
-/
def StandardIntegral (F : V → G → Λ → ℂ) (H : W → G → Λ → ℂ)
    (μ : Measure G) (T : π.IntertwiningMap τ) : Prop :=
  ∀ v x l, Integrable (fun n ↦ F v (n * x) l) μ ∧
    H (T v) x l = ∫ n, F v (n * x) l ∂μ

namespace StandardIntegral

variable {F : V → G → Λ → ℂ} {H : W → G → Λ → ℂ} {J : Z → G → Λ → ℂ}
  {μ ν ξ : Measure G} {A : π.IntertwiningMap τ} {B : τ.IntertwiningMap σ}
  {C : π.IntertwiningMap σ}

omit [MeasurableMul₂ G] in
/-- A separating target realization determines the operator uniquely.

Blueprint: unitary_shimura.parabolic_integrals
-/
theorem unique (h : StandardIntegral F H μ A) {A' : π.IntertwiningMap τ}
    (h' : StandardIntegral F H μ A') (hi : Function.Injective H) : A = A' :=
  DFunLike.ext _ _ fun v ↦ hi (funext fun x ↦ funext fun l ↦
    (h v x l).2.trans (h' v x l).2.symm)

omit [MeasurableMul₂ G] in
/-- The measure concentrated at the identity gives the identity map.

Blueprint: unitary_shimura.parabolic_integrals
-/
theorem identity {A₀ : π.IntertwiningMap π} (h : StandardIntegral F F (Measure.dirac 1)
    (π := π) (τ := π) (T := A₀)) (hi : Function.Injective F) [MeasurableSingletonClass G] :
    A₀ = IntertwiningMap.id π := by
  refine DFunLike.ext _ _ fun v ↦ hi (funext fun x ↦ funext fun l ↦ ?_)
  rw [(h v x l).2, integral_dirac, one_mul]
  rfl

/-- Two given factors already realize the direct operator if the
direct scalar integrals converge absolutely.

Blueprint: unitary_shimura.parabolic_integrals
-/
theorem of_comp [SFinite μ] [SFinite ν]
    (hA : StandardIntegral F H μ A) (hB : StandardIntegral H J ν B)
    (hc : ∀ v x l, Integrable (fun n ↦ F v (n * x) l) ξ)
    (hm : (ν.prod μ).map (fun p : G × G ↦ p.2 * p.1) = ξ) :
    StandardIntegral F J ξ (B.comp A) := by
  intro v x l
  refine ⟨hc v x l, ?_⟩
  change J (B (A v)) x l = _
  symm
  let m := fun p : G × G ↦ p.2 * p.1
  have hmeas : Measurable m := measurable_snd.mul measurable_fst
  have hint := hc v x l
  rw [← hm] at hint ⊢
  rw [integral_map hmeas.aemeasurable hint.aestronglyMeasurable,
    integral_prod (fun p : G × G ↦ F v (m p * x) l) (hint.comp_measurable hmeas),
    (hB (A v) x l).2]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun b ↦ ?_
  change (∫ a, F v (a * b * x) l ∂μ) = H (A v) (b * x) l
  rw [(hA v (b * x) l).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦
    congrArg (fun y ↦ F v y l) (mul_assoc a b x))

/-- The product measure in a minimal string implies the composition law.
All three modules can have different underlying spaces.

Blueprint: unitary_shimura.parabolic_integrals
-/
theorem comp [SFinite μ] [SFinite ν]
    (hA : StandardIntegral F H μ A) (hB : StandardIntegral H J ν B)
    (hC : StandardIntegral F J ξ C) (hi : Function.Injective J)
    (hm : (ν.prod μ).map (fun p : G × G ↦ p.2 * p.1) = ξ) :
    C = B.comp A :=
  unique hC (of_comp hA hB (fun v x l ↦ (hC v x l).1) hm) hi

/-- A scalar normalization preserves the equality when its scalars multiply.

Blueprint: unitary_shimura.parabolic_integrals
-/
theorem rescale_comp (h : C = B.comp A) {a b c : ℂ} (hc : c = b * a) :
    c • C = (b • B).comp (a • A) := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [h, hc]
  change (b * a) • B (A v) = b • B (a • A v)
  rw [map_smul, smul_smul]

end StandardIntegral

end Langlands.RealCoveringGroups
