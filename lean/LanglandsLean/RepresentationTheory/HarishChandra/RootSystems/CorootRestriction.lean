import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanKillingLengths
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedSimpleExpansion
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitCorootDual

/-! # Simple complex coroots from the restriction of complex roots -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra LieModule
open Langlands.HarishChandra.Jacquet

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsCrystallographic] {b : R.Base}
  {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each simple restricted coroot has strictly positive squared Killing length.

Blueprint: unitary_shimura.coroot_restriction
-/
theorem restricted_length (B : (IsKilling.rootSystem t).Base)
    (Z : Dual ℝ X × Dual ℝ X → t)
    (hp : ∀ k ∈ B.support, (∀ y, k.val (Z (y,0)) = 0) ∨
      ∃ i, b.IsPos i ∧ ∃ a : ℝ, 0 ≤ a ∧
        ∀ y, k.val (Z (y,0)) = (↑(a * y (R.root i)) : ℂ))
    (he : ∀ i : b.support, ∃ k : t.root, ∀ y, k.val (Z (y,0)) = (y (R.root i) : ℂ)) (i : b.support) :
    ∃ d : ℝ, 0 < d ∧ traceForm ℂ t s (Z (R.coroot' i,0)) (Z (R.coroot' i,0)) = (d : ℂ) := by
  have hpos (k) (hk : k ∈ B.support) := restricted_expansion b
    (fun y ↦ k.val (Z (y,0))) (hp k hk)
  have hr (y) (k : t.root) : ∃ r : ℝ, k.val (Z (y,0)) = (r : ℂ) := by
    refine real_root_values B (Z (y,0)) ?_ k
    intro j hj
    obtain ⟨c,_,h⟩ := hpos j hj
    exact ⟨_,h y⟩
  have hn (i : b.support) : ∃ k : t.root, k.val (Z (R.coroot' i,0)) ≠ 0 := by
    obtain ⟨k,hk⟩ := he i
    have hi : R.coroot' i (R.root i) = 2 := R.coroot_root_two i
    exact ⟨k,by rw [hk,hi]; norm_num⟩
  exact real_killing_length _ (hr _) (hn i)

set_option maxHeartbeats 2400000 in
/-- Under the usual compatibility of the two bases, the coefficients
of the restriction are rescaled by the ratio of the squared Killing lengths.

Blueprint: unitary_shimura.coroot_restriction
-/
theorem IsCorootProjection.of_restriction (B : (IsKilling.rootSystem t).Base)
    (Z : Dual ℝ X × Dual ℝ X → t) (U : Set t)
    (ha : ∀ y z, Z (y-z,0) = Z (y,0) - Z (z,0))
    (hc : ∀ (r : ℝ) y, Z (r • y,0) = (r : ℂ) • Z (y,0))
    (hp : ∀ k ∈ B.support, (∀ y, k.val (Z (y,0)) = 0) ∨
      ∃ i, b.IsPos i ∧ ∃ a : ℝ, 0 ≤ a ∧
        ∀ y, k.val (Z (y,0)) = (↑(a * y (R.root i)) : ℂ))
    (he : ∀ i : b.support, ∃ k : t.root, ∀ y, k.val (Z (y,0)) = (y (R.root i) : ℂ))
    (hs : ∀ (i : b.support) x y,
      traceForm ℂ t s (Z (splitPull R (RootPairing.weylGroup.ofIdx R i) (x,0)))
        (Z (splitPull R (RootPairing.weylGroup.ofIdx R i) (y,0))) =
          traceForm ℂ t s (Z (x,0)) (Z (y,0)))
    (hu : ∀ H : t, (∀ y, traceForm ℂ t s H (Z (y,0)) = 0) → H ∈ U) :
    IsCorootProjection b B Z U := by
  have hpos (k) (hk : k ∈ B.support) := restricted_expansion b
    (fun y ↦ k.val (Z (y,0))) (hp k hk)
  choose d hd hd' using restricted_length (b := b) B Z hp he
  refine ⟨ha,fun k hk ↦ ?_⟩
  obtain ⟨a,ha',h⟩ := hpos k hk
  obtain ⟨m,hm,_,hκ⟩ := coroot_length k
  refine ⟨fun i ↦ a i * m / d i,fun i ↦ div_nonneg (mul_nonneg (ha' i) hm.le) (hd i).le,?_⟩
  apply hu
  intro y
  change traceForm ℂ t s (IsKilling.coroot k.val -
    ∑ i, (↑(a i * m / d i) : ℂ) • Z (R.coroot' i,0)) (Z (y,0)) = 0
  apply (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0))
  rw [map_sub,LinearMap.sub_apply,mul_sub,hκ,h y,mul_zero,sub_eq_zero,map_sum,
    LinearMap.sum_apply,Complex.ofReal_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := split_coroot_dual R i Z (traceForm ℂ t s) ha hc (hs i) y
  rw [hd' i] at hi
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_mul,mul_left_comm (2 : ℂ),hi]
  have hn' : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
  field_simp

end Langlands.RealCoveringGroups.StandardIntegral
