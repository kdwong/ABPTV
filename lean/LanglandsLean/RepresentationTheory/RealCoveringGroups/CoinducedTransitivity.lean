import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction

/-!
# Transitivity of coinduction in the equivariant-function realization

Evaluation at the intermediate identity is inverse to currying after
multiplication. The smoothness criterion uses joint smoothness of the
evaluations, with the original finite-dimensional inducing space as target.
-/

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

open Representation

section Algebraic

variable {R B P G V : Type*} [Semiring R] [Monoid B] [Monoid P] [Monoid G]
  [AddCommMonoid V] [Module R V]
  (φ : B →* P) (ψ : P →* G) (σ : Representation R B V)

/-- Evaluation at the identity of the intermediate monoid intertwines
iterated and single coinduction. Its inverse sends `f` to the function
whose evaluation at `g` and `p` is `f (ψ p * g)`.

Blueprint: unitary_shimura.coinduced_transitivity
-/
def coinducedTransitivity : (coind ψ (coind φ σ)).Equiv (coind (ψ.comp φ) σ) := by
  let e : coindV ψ (coind φ σ) ≃ₗ[R] coindV (ψ.comp φ) σ := {
    toFun := fun F ↦ ⟨fun g ↦ (F.val g).val 1, by
      intro b g
      have h₁ := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property (φ b) g)
      change (F.val (ψ (φ b) * g)).val 1 = (F.val g).val (1 * φ b) at h₁
      rw [one_mul] at h₁
      exact h₁.trans (by simpa only [mul_one] using (F.val g).property b 1)⟩
    invFun := fun f ↦ ⟨fun g ↦ ⟨fun p ↦ f.val (ψ p * g), by
      intro b p
      simpa only [map_mul, mul_assoc, MonoidHom.comp_apply] using f.property b (ψ p * g)⟩, by
      intro p g
      apply Subtype.ext
      funext q
      change f.val (ψ q * (ψ p * g)) = f.val (ψ (q * p) * g)
      rw [map_mul, mul_assoc]⟩
    left_inv := by
      intro F
      apply Subtype.ext
      funext g
      apply Subtype.ext
      funext p
      change (F.val (ψ p * g)).val 1 = (F.val g).val p
      have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property p g)
      change _ = (F.val g).val (1 * p) at h
      simpa only [one_mul] using h
    right_inv := by
      intro f
      apply Subtype.ext
      funext g
      change f.val (ψ 1 * g) = f.val g
      rw [map_one, one_mul]
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact Representation.Equiv.mk e (fun _ ↦ rfl)

/-- Evaluation under the transitivity isomorphism is evaluation at the
identity of the intermediate monoid.

Blueprint: unitary_shimura.coinduced_transitivity
-/
@[simp] theorem coinducedTransitivity_apply (F : coindV ψ (coind φ σ)) (g : G) :
    (coinducedTransitivity φ ψ σ F).val g = (F.val g).val 1 := rfl

/-- Every evaluation of an iterated equivariant function is recovered by
evaluating its image at the corresponding product.

Blueprint: unitary_shimura.coinduced_transitivity
-/
theorem coinducedTransitivity_eval (F : coindV ψ (coind φ σ)) (p : P) (g : G) :
    (coinducedTransitivity φ ψ σ F).val (ψ p * g) = (F.val g).val p := by
  have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property p g)
  change (F.val (ψ p * g)).val 1 = (F.val g).val (1 * p) at h
  simpa only [coinducedTransitivity_apply, one_mul] using h

end Algebraic

section Smooth

variable {B P G V EP HP EG HG : Type*}
  [Group B] [Group P] [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] [TopologicalSpace P]
  {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG] [TopologicalSpace G]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]

/-- Smoothness of the singly coinduced function is equivalent to joint
smoothness of the evaluations of the iterated coinduced function.

Blueprint: unitary_shimura.coinduced_transitivity
-/
theorem contMDiff_coinducedTransitivity_iff
    (φ : B →* P) (ψ : P →* G) (σ : Representation ℂ B V)
    (hψ : ContMDiff IP IG ∞ ψ) (F : coindV ψ (coind φ σ)) :
    ContMDiff IG 𝓘(ℝ, V) ∞ (coinducedTransitivity φ ψ σ F).val ↔
      ContMDiff (IP.prod IG) 𝓘(ℝ, V) ∞ (fun x : P × G ↦ (F.val x.2).val x.1) := by
  constructor
  · intro h
    have hmul : ContMDiff (IP.prod IG) IG ∞ (fun x : P × G ↦ ψ x.1 * x.2) :=
      (hψ.comp contMDiff_fst).mul contMDiff_snd
    simpa only [Function.comp_def, coinducedTransitivity_eval] using h.comp hmul
  · intro h
    have hi : ContMDiff IG (IP.prod IG) ∞ (fun g : G ↦ ((1 : P), g)) :=
      contMDiff_const.prodMk contMDiff_id
    change ContMDiff IG 𝓘(ℝ, V) ∞ (fun g : G ↦ (coinducedTransitivity φ ψ σ F).val g)
    simpa only [Function.comp_def, coinducedTransitivity_apply] using
      h.comp hi

omit [NormedSpace ℝ V] [TopologicalSpace P] [TopologicalSpace G] in
/-- Transitivity preserves compact finiteness for the action of a specified
subgroup acting by right translation.

Blueprint: unitary_shimura.coinduced_transitivity
-/
theorem mem_kFiniteVectors_coinducedTransitivity_iff {K : Type*} [Group K]
    (i : K →* G) (φ : B →* P) (ψ : P →* G) (σ : Representation ℂ B V)
    (F : coindV ψ (coind φ σ)) :
    coinducedTransitivity φ ψ σ F ∈ kFiniteVectors ((coind (ψ.comp φ) σ).comp i) ↔
      F ∈ kFiniteVectors ((coind ψ (coind φ σ)).comp i) := by
  let e := coinducedTransitivity φ ψ σ
  let ρK : Representation ℂ K (coindV ψ (coind φ σ)) := (coind ψ (coind φ σ)).comp i
  let τK : Representation ℂ K (coindV (ψ.comp φ) σ) := (coind (ψ.comp φ) σ).comp i
  let eK : Representation.Equiv ρK τK :=
    Representation.Equiv.mk e.toLinearEquiv (fun k ↦ e.toIntertwiningMap.isIntertwining' (i k))
  change eK F ∈ kFiniteVectors τK ↔ F ∈ kFiniteVectors ρK
  constructor
  · intro h
    have hh := map_mem_kFiniteVectors (V := coindV (ψ.comp φ) σ)
      (W := coindV ψ (coind φ σ)) (ρ := τK) (τ := ρK) eK.symm.toIntertwiningMap (v := eK F) h
    exact (eK.symm_apply_apply F) ▸ hh
  · exact map_mem_kFiniteVectors (V := coindV ψ (coind φ σ))
      (W := coindV (ψ.comp φ) σ) (ρ := ρK) (τ := τK) eK.toIntertwiningMap

end Smooth

end Langlands.RealCoveringGroups
