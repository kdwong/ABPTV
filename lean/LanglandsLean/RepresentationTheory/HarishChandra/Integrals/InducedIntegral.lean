import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionExact
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals

/-! # Inducing standard integrals from a Levi subgroup -/

noncomputable section

open MeasureTheory LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

variable {G L Λ U U' V W : Type*} [Group G] [MeasurableSpace G] [Group L] [MeasurableSpace L]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {F : U → L → Λ → ℂ} {J : U' → L → Λ → ℂ} {μ : Measure L}
  (j : L →* G) (F' : V → G → Λ → ℂ) (J' : W → G → Λ → ℂ)
  (hj : AEMeasurable j μ) (hf : ∀ v x a, AEStronglyMeasurable
    (fun y ↦ F' v (y * x) a) (μ.map j))

include hj hf in
/-- A common outer parabolic reduces the integral to the Levi integral.

Blueprint: unitary_shimura.induced_integral
-/
theorem induced {D B : Type*} [Monoid D] [Monoid B]
    {π : Representation ℂ D V} {τ : Representation ℂ D W}
    {ρ : Representation ℂ B U} {ρ' : Representation ℂ B U'}
    {A : IntertwiningMap ρ ρ'} (hA : StandardIntegral F J μ A)
    (p : V → U) (q : W → U') (T : IntertwiningMap π τ)
    (hT : ∀ v, q (T v) = A (p v))
    (hs : ∀ x : G, ∃ (l : L) (k : D) (c : ℂ),
      (∀ v y a, F' v (j y * x) a = c * F (p (π k v)) (y * l) a) ∧
      ∀ w a, J' w x a = c * J (q (τ k w)) l a) :
    StandardIntegral F' J' (μ.map j) T := by
  intro v x a
  obtain ⟨l, k, c, he, hh⟩ := hs x
  obtain ⟨hi, h⟩ := hA (p (π k v)) l a
  constructor
  · apply (integrable_map_measure (hf v x a) hj).mpr
    exact (hi.const_mul c).congr (Filter.Eventually.of_forall fun y ↦ (he v y a).symm)
  · rw [integral_map hj (hf v x a), hh, ← T.isIntertwining, hT, h, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (he v y a).symm)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {K H g q l : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing q] [LieAlgebra ℂ q] [LieRing l] [LieAlgebra ℂ l]
  (P : HarishChandraPair K g) (i : H →* K) (u : q →ₗ⁅ℂ⁆ g) (r : q →ₗ⁅ℂ⁆ l)
  (ν : LieCharacter ℂ l)
  {ρ : Representation ℂ H U} {ρ' : Representation ℂ H U'}
  {d : l →ₗ⁅ℂ⁆ Module.End ℂ U} {d' : l →ₗ⁅ℂ⁆ Module.End ℂ U'}
  {π : Representation ℂ (FreeMonoid (K ⊕ g)) V} {τ : Representation ℂ (FreeMonoid (K ⊕ g)) W}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

local notation "I₁" => (Parabolic.induction r ν ρ d P i u)
local notation "I₂" => (Parabolic.induction r ν ρ' d' P i u)
local notation "p₁" => (compact_evaluation P i u r ν ρ d)
local notation "p₂" => (compact_evaluation P i u r ν ρ' d')

include hj hf in
/-- Construct the ambient operator from the intertwiner in the intermediate
Levi. For adjacent parabolics this is the rank-one reduction.

Blueprint: unitary_shimura.induced_integral
-/
theorem adjacent {A : Hom ρ d ρ' d'} (hA : StandardIntegral F J μ A)
    (b : Representation.Equiv (I₁).obj.ρ π) (b' : Representation.Equiv (I₂).obj.ρ τ)
    (hs : ∀ x : G, ∃ (z : L) (k : FreeMonoid (K ⊕ g)) (c : ℂ),
      (∀ v y a, F' v (j y * x) a = c * F (p₁ (b.symm (π k v))) (y * z) a) ∧
      ∀ w a, J' w x a = c * J (p₂ (b'.symm (τ k w))) z a) :
    ∃ T : IntertwiningMap π τ, StandardIntegral F' J' (μ.map j) T ∧
      ∀ v, p₂ (b'.symm (T v)) = A (p₁ (b.symm v)) := by
  let T := b'.toIntertwiningMap.comp
    ((inducedHom P i u r ν A).comp b.symm.toIntertwiningMap)
  have he (v : V) : p₂ (b'.symm (T v)) = A (p₁ (b.symm v)) := by
    change p₂ (b'.symm (b' (inducedHom P i u r ν A (b.symm v)))) = _
    rw [b'.symm_apply_apply]
    exact inducedHom_apply P i u r ν A _
  exact ⟨T, induced j F' J' hj hf hA (fun v ↦ p₁ (b.symm v)) (fun w ↦ p₂ (b'.symm w))
    T he hs, he⟩

end Langlands.RealCoveringGroups.StandardIntegral
