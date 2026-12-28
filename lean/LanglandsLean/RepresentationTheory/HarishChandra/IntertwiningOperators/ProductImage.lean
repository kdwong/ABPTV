import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongOperator
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneConstruction
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellTranslation

/-! # The simple image of the operator constructed by factorization -/

noncomputable section

open MeasureTheory Filter
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open Langlands.HarishChandra

variable {V W G N Λ : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [MeasurableSpace G] [MeasurableSpace N]
  {F : V → G → Λ → ℂ} {J : W → G → Λ → ℂ} {ι : N → G} {μ : Measure N}

/-- Specialization of a standard integral to the identity in the target.

Blueprint: unitary_shimura.product_image
-/
theorem at_identity {D : Type*} [Monoid D] {π : Representation ℂ D V}
    {η : Representation ℂ D W} {T : π.IntertwiningMap η}
    (hi : AEMeasurable ι μ) (hT : StandardIntegral F J (μ.map ι) T) (v : V) (l : Λ) :
    J (T v) 1 l = ∫ n, F v (ι n) l ∂μ := by
  obtain ⟨hint, he⟩ := hT v 1 l
  rw [he, integral_map hi hint.aestronglyMeasurable]
  simp only [mul_one]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g L E : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [Monoid L] [AddCommGroup E] [Module ℂ E] [One N] [TopologicalSpace N]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)

set_option quotPrecheck false
local notation "D" => FreeMonoid (K ⊕ g)
local notation "U" => (finitePart ρ.dual).toSubmodule
local notation "X" => (joint ρ σ)
local notation "Xdual" => (joint (dual ρ) (dualLie h))

set_option maxHeartbeats 900000 in
/-- For a string ending at the opposite parabolic, apply this to
string_integral or word_integral. There is no need to supply a separate
long operator or to postulate an identification of its image.

Blueprint: unitary_shimura.product_image
-/
theorem langlands_quotient {π : Representation ℂ D V} (hπ : π = X)
    {η : Representation ℂ D W} {T : π.IntertwiningMap η}
    (hi : AEMeasurable ι μ) (hT : StandardIntegral F J (μ.map ι) T)
    (j : L →* FreeMonoid (K ⊕ g)) {τ : Representation ℂ L E} [τ.IsIrreducible]
    (p : IntertwiningMap (η.comp j) τ) (hp : ∀ y, (∀ w, p (η w y) = 0) → y = 0)
    (e : U →ₗ[ℂ] Module.Dual ℂ E) (he : ∀ f : U, (∀ w, e (Xdual w f) = 0) → f = 0)
    {m : V →ₗ[ℂ] U →ₗ[ℂ] ℝ → ℂ} {s : ℝ → ℂ} {c : ℝ → N → N}
    {B : V → U → N → N → ℂ} (a : g)
    (hm : IsAnalyticCoefficient (σ a) (U).subtype.flip m)
    (ho : OpenCellFormula m s μ c B)
    (l : U → Λ) (hJ : ∀ y f, J y 1 (l f) = e f (p y))
    (hF : ∀ v f, ∀ᵐ n ∂μ, F v (ι n) (l f) = B v f n 1)
    (hne : ∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0) :
    IsGreatest {S : Subrepresentation π | S ≠ ⊤} (T.ker _ _) ∧
    (T.range _ _).toRepresentation.IsIrreducible ∧
    ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (δ : Representation ℂ D Z),
      δ.IsIrreducible → ∀ q : IntertwiningMap π δ, Function.Surjective q →
      ∃! α : Representation.Equiv δ (T.range _ _).toRepresentation,
        ∀ v, (α (q v)).val = T v := by
  subst π
  have hv (v : V) (f : U) : e f (p (T v)) = ∫ n, B v f n 1 ∂μ := by
    rw [← hJ, at_identity hi hT]
    exact integral_congr_ae (hF v f)
  have hn : T ≠ 0 := by
    intro hz
    obtain ⟨v, f, hne⟩ := hne
    apply hne
    rw [← hv, hz]
    change e f (p 0) = 0
    rw [map_zero, map_zero]
  have hk : IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _) := by
    refine ker_isGreatest_of_coefficients h j T hn p hp e he fun v f hf ↦ ?_
    have hz := hm.vanish v f (fun n ↦ by
      have hw := hf ((FreeMonoid.of (.inr a)) ^ n)
      rw [map_pow] at hw
      exact hw)
    have hl := ho.leading v f
    simp only [hz, Pi.zero_apply, mul_zero] at hl
    rw [hv]
    exact tendsto_nhds_unique hl tendsto_const_nhds
  exact ⟨hk, irreducible_range T hk, fun _ _ q hq ↦ equiv_range_of_simple_quotient T hk q hq⟩

end Langlands.RealCoveringGroups.StandardIntegral
