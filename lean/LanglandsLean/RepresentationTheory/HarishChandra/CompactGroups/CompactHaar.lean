import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.AlgebraicAverage
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactBilinear
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Comparison of the two compact averages -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

open Langlands.HarishChandra

variable {K R V W : Type*} [Group K] [Group R] [TopologicalSpace R] [CompactSpace R]
  [MeasurableSpace R] [OpensMeasurableSpace R] [MeasurableMul R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  (hG : G.IsReductive) (u : R →* K) (hd : G.Dense u)
  (hc : ∀ f, G.Regular f → Continuous (f ∘ u))
  (dk : Measure R) [IsProbabilityMeasure dk] [Measure.IsMulRightInvariant dk]

include hG hd hc

/-- Integration on the compact real form equals the algebraic average
normalized by restriction to the invariant subspace.

Blueprint: unitary_shimura.compact_haar
-/
theorem compact_haar_average (hr : G.IsRational ρ) (q l : Module.Dual ℂ V)
    (hi : ∀ k v, l (ρ k v) = l v) (hz : ∀ v ∈ ρ.invariants, l v = q v) (v : V) :
    l v = ∫ k, q (ρ (u k) v) ∂dk := by
  have hq (x : V) : Integrable (fun k ↦ q (ρ (u k) x)) dk :=
    (hc _ (hr.2 x q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let m : Module.Dual ℂ V := {
    toFun x := ∫ k, q (ρ (u k) x) ∂dk
    map_add' x y := by simp only [map_add]; exact integral_add (hq x) (hq y)
    map_smul' c x := by simp only [map_smul, RingHom.id_apply, integral_smul] }
  have hm (k : K) (x : V) : m (ρ k x) = m x := by
    refine hd.ext (hr.2 x m) (G.regular_const (m x)) (fun a ↦ ?_) k
    change (∫ b, q (ρ (u b) (ρ (u a) x)) ∂dk) = ∫ b, q (ρ (u b) x) ∂dk
    simpa only [map_mul, Module.End.mul_apply] using
      (integral_mul_right_eq_self (μ := dk) (fun b ↦ q (ρ (u b) x)) a)
  have he (x : V) (hx : x ∈ ρ.invariants) : m x = q x := by
    change (∫ k, q (ρ (u k) x) ∂dk) = q x
    simp [show ∀ k, ρ k x = x from hx]
  exact sub_eq_zero.mp (vanish_on_invariants (hr.semisimple hG) (l - m)
    (fun k x ↦ by simp only [LinearMap.sub_apply, hi, hm])
    (fun x hx ↦ by rw [LinearMap.sub_apply, hz x hx, he x hx, sub_self]) v)

/-- Application to a bilinear form and its average.

Blueprint: unitary_shimura.compact_haar
-/
theorem compact_haar_pairing (ht : G.IsRational τ) (hr : G.IsRational ρ)
    (B Q : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hi : ∀ k w v, B (τ k w) (ρ k v) = B w v)
    (hz : ∀ z ∈ (τ.tprod ρ).invariants, TensorProduct.lift B z = TensorProduct.lift Q z)
    (w : W) (v : V) : B w v = ∫ k, Q (τ (u k) w) (ρ (u k) v) ∂dk := by
  have h (k) (z : W ⊗[ℂ] V) :
      TensorProduct.lift B (τ.tprod ρ k z) = TensorProduct.lift B z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b => simpa only [Representation.tprod_apply, TensorProduct.map_tmul,
        TensorProduct.lift.tmul] using hi k a b
  simpa only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul] using
    compact_haar_average hG u hd hc dk (rational_tensor ht hr)
      (TensorProduct.lift Q) (TensorProduct.lift B) h hz (w ⊗ₜ[ℂ] v)

end Langlands.RealCoveringGroups
