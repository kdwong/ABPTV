import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetAction
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # The restriction of Casselman duality used for leading terms -/

noncomputable section

open Langlands.RealCoveringGroups Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K g V : Type*} [Group H] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : IsGKModule P ρ σ) (i : H →* K)
  {N : Set (Module.End ℂ (finitePart ρ.dual).toSubmodule)}
  {a : g} {χ : ℂ}
  {ha : ∀ n, power N n ≤ (power N n).comap (dualLie h a)}

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "Z" => (weightSpace ha χ)
local notation "X₀" => (joint ρ σ)

/-- Properties of the pairing on an extremal eigenspace in the
completion. Naturality is needed only for inclusions in two copies
of the same representation. No inducing representation enters.

Blueprint: harish_chandra.jacquet_pairing
-/
structure IsLeadingPairing (B : V →ₗ[ℂ] Module.Dual ℂ Z) : Prop where
  injective : ∀ z, (∀ v, B v z = 0) → z = 0
  compact : ∀ k v (z z' : Z), Acts (dual ρ (i k)⁻¹) z.val z'.val →
    B (ρ (i k) v) z = B v z'
  infinitesimal : ∀ Y v (z z' : Z), Acts (dualLie h Y) z.val z'.val →
    B (σ Y v) z = -B v z'
  restriction : ∀ U : Submodule ℂ (V × V),
    (∀ d v w, (v,w) ∈ U → (X₀ d v, X₀ d w) ∈ U) →
    ∀ z z' : Z, (∀ n, ∃ f g : F,
      (power N n).mkQ f = component N n z.val ∧
      (power N n).mkQ g = component N n z'.val ∧
      ∀ v w, (v,w) ∈ U → f.val v = g.val w) →
    ∀ v w, (v,w) ∈ U → B v z = B w z'

variable {h i}

private theorem annihilator_polynomial {U : Submodule ℂ (V × V)}
    (hu : ∀ d v w, (v,w) ∈ U → (X₀ d v, X₀ d w) ∈ U)
    (p : Polynomial ℂ) (f g : F) (he : ∀ v w, (v,w) ∈ U → f.val v = g.val w)
    (v w : V) (hv : (v,w) ∈ U) :
    (aeval (dualLie h a) p f).val v = (aeval (dualLie h a) p g).val w := by
  induction p using Polynomial.induction_on generalizing f g with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply]
    exact congrArg (c • ·) (he _ _ hv)
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
    exact congrArg₂ (· + ·) (hp f g he) (hq f g he)
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, Module.End.mul_apply]
    exact ih _ _ (fun x y hxy ↦ congrArg Neg.neg
      (he _ _ (hu (FreeMonoid.of (.inr a)) x y hxy)))

set_option maxHeartbeats 650000 in
/-- Equality of matrix coefficients implies equality of the values
of the pairing on their projections to the extremal space.

Blueprint: harish_chandra.jacquet_pairing
-/
theorem IsLeadingPairing.coefficient_eq {B : V →ₗ[ℂ] Module.Dual ℂ Z}
    (hb : IsLeadingPairing h i B)
    (b : F →ₗ[ℂ] Z) (p : ℕ → Polynomial ℂ)
    (hp : ∀ f n, (power N n).mkQ (aeval (dualLie h a) (p n) f) =
      component N n (b f).val)
    (v w : V) (f g : F) (he : ∀ d, f.val (X₀ d v) = g.val (X₀ d w)) :
    B v (b f) = B w (b g) := by
  let U := Submodule.span ℂ (Set.range fun d ↦ (X₀ d v, X₀ d w))
  have hu (d) (x y) (hxy : (x,y) ∈ U) : (X₀ d x, X₀ d y) ∈ U := by
    let T := (X₀ d).prodMap (X₀ d)
    suffices U ≤ U.comap T from this hxy
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e,rfl⟩
    change (X₀ d (X₀ e v), X₀ d (X₀ e w)) ∈ U
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hf (x y) (hxy : (x,y) ∈ U) : f.val x = g.val y := by
    let l := f.val.comp (LinearMap.fst ℂ V V) - g.val.comp (LinearMap.snd ℂ V V)
    have hle : U ≤ LinearMap.ker l := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨d,rfl⟩
      exact sub_eq_zero.mpr (he d)
    exact sub_eq_zero.mp (hle hxy)
  refine hb.restriction U hu (b f) (b g) (fun n ↦ ⟨_,_,hp f n,hp g n,
    annihilator_polynomial hu (p n) f g hf⟩) v w ?_
  refine Submodule.subset_span ⟨1, ?_⟩
  simp only [map_one, Module.End.one_apply]

end Langlands.HarishChandra.Jacquet
