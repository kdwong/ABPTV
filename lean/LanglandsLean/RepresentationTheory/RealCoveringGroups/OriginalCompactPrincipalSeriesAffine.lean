import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic

/-!
# Affine dependence of the original compact principal-series Lie action

The compact restriction maps are literal restriction of the original
inducing functions. Their transported Lie actions are conjugates of the
original differentiated right translations. Affine dependence is proved
from their actual inverse formulas and original manifold derivatives.
The original full Cartan parameter space, including its centre, is kept.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalCompactAffineCoinducedAddCommGroup
    {B G K V : Type*} [Monoid B] [Monoid G] [Monoid K]
    [AddCommGroup V] [Module ℂ V] (i : K →* G) (χ : B →* G)
    (σ : Representation ℂ B V)
    (S : Subrepresentation ((Representation.coind χ σ).comp i)) :
    AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV χ σ) S.toSubmodule

local instance originalCompactAffineRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- On the same literal compact realization, every original normalized
principal-series Lie action is affine along every complex parameter line.
No formula for that dependence is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_compactPrincipalSeries_lieAction_affine
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ)) :
    let C := B.comap K.subtype
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
      (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
    let P := fun ν ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    let d := fun ν ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ν
    ∃ e : ∀ ν : A →ₗ[ℝ] ℂ,
        Representation.Equiv (P ν).toRepresentation Q.toRepresentation,
      (∀ ν f u, (e ν f).val.val u = f.val.val (u : G)) ∧
      (∀ ν F g, ((e ν).symm F).val.val g =
        Complex.exp ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
          (∑ α ∈ roots, α)) (logA (b g)).toAdd) * F.val.val (k g)) ∧
      let D := fun ν ↦ ((e ν).toLinearEquiv.lieConj.toLieHom).comp (d ν)
      ∀ (ν₀ «λ» : A →ₗ[ℝ] ℂ) (z : ℂ) (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G),
        D (ν₀ + z • «λ») X = D ν₀ X + z • (D (ν₀ + «λ») X - D ν₀ X) := by
  classical
  dsimp only
  let C := B.comap K.subtype
  let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
    (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
  let P := fun ν ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let d := fun ν ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
    (Representation.trivial ℂ M ℂ) roots ν
  let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  have hE := exists_original_common_compact_principalSeries_realization
    B K M hM hsq m logA hm hlog b k hBK hb hk roots
  choose e he heInv using hE
  let D := fun ν ↦ ((e ν).toLinearEquiv.lieConj.toLieHom).comp (d ν)
  refine ⟨e, he, heInv, ?_⟩
  change ∀ (ν₀ «λ» : A →ₗ[ℝ] ℂ) (z : ℂ)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G),
      D (ν₀ + z • «λ») X = D ν₀ X + z • (D (ν₀ + «λ») X - D ν₀ X)
  intro ν₀ «λ» z
  have hpoint (ν : A →ₗ[ℝ] ℂ) (c : ℂ) (X : GroupLieAlgebra 𝓘(ℝ, EG) G)
      (F : Q.toSubmodule) (u : K) :
      (D ν (c ⊗ₜ[ℝ] X) F).val.val u =
        c * rightTranslationDerivative 𝓘(ℝ, EG) X
          ((e ν).symm F).val.val (u : G) := by
    change (e ν (d ν (c ⊗ₜ[ℝ] X) ((e ν).symm F))).val.val u = _
    rw [he]
    exact differentiatedInducedAction_tmul_apply
      (I := 𝓘(ℝ, EG)) K.subtype B.subtype
        (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ)
          roots ν) c X ((e ν).symm F) (u : G)
  have hreal (X : GroupLieAlgebra 𝓘(ℝ, EG) G) (F : Q.toSubmodule) (u : K) :
      (D (ν₀ + z • «λ») (1 ⊗ₜ[ℝ] X) F).val.val u =
        (D ν₀ (1 ⊗ₜ[ℝ] X) F).val.val u +
          z * ((D (ν₀ + «λ») (1 ⊗ₜ[ℝ] X) F).val.val u -
            (D ν₀ (1 ⊗ₜ[ℝ] X) F).val.val u) := by
    let h : G → A := fun g ↦ (logA (b g)).toAdd
    let F₀ : G → ℂ := fun g ↦ F.val.val (k g)
    have hh : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, A) ∞ h := hlog.comp hb
    have hF₀ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, ℂ) ∞ F₀ := F.property.1.comp hk
    have hzero : h (u : G) = 0 :=
      original_logarithm_global_factor_zero_on_compact B K M hM hsq logA b k hBK u
    let Y := mulInvariantVectorField X (u : G)
    have hthree := normalized_exponential_mfderiv_three_parameters
      𝓘(ℝ, EG) (ν₀ + ρ₀) «λ» h F₀ (u : G)
        (hh.mdifferentiableAt (by simp)) (hF₀.mdifferentiableAt (by simp)) hzero Y z
    have hfun (ν : A →ₗ[ℝ] ℂ) :
        ((e ν).symm F).val.val =
          (fun g ↦ Complex.exp ((ν + ρ₀) (h g)) * F₀ g) := by
      funext g
      exact heInv ν F g
    have hnormalized (w : ℂ) : ν₀ + w • «λ» + ρ₀ = ν₀ + ρ₀ + w • «λ» := by abel
    have hnormalized₁ : ν₀ + «λ» + ρ₀ = ν₀ + ρ₀ + «λ» := by abel
    simp only [hpoint, one_mul]
    rw [rightTranslationDerivative_eq_invariantField (((e (ν₀ + z • «λ»)).symm F).property.1),
      rightTranslationDerivative_eq_invariantField (((e ν₀).symm F).property.1),
      rightTranslationDerivative_eq_invariantField (((e (ν₀ + «λ»)).symm F).property.1)]
    simp only [hfun, hnormalized, hnormalized₁]
    exact hthree
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_self, smul_zero, add_zero]
  | tmul c X =>
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change (D (ν₀ + z • «λ») (c ⊗ₜ[ℝ] X) F).val.val u =
      (D ν₀ (c ⊗ₜ[ℝ] X) F).val.val u +
        z * ((D (ν₀ + «λ») (c ⊗ₜ[ℝ] X) F).val.val u -
          (D ν₀ (c ⊗ₜ[ℝ] X) F).val.val u)
    have hscale (ν : A →ₗ[ℝ] ℂ) :
        (D ν (c ⊗ₜ[ℝ] X) F).val.val u =
          c * (D ν (1 ⊗ₜ[ℝ] X) F).val.val u := by
      rw [hpoint, hpoint, one_mul]
    rw [hscale, hscale, hscale, hreal]
    ring
  | add X Y hX hY =>
    simp only [map_add, hX, hY]
    module

end Langlands.RealCoveringGroups
