import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.IdealKilling
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneKilling
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactCartanOrthogonal

/-! # Compatible complex and split Cartans of a Harish-Chandra pair -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra LieModule

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

universe w

variable {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsCrystallographic] [R.IsRootSystem] {b : R.Base}
  {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K g u : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] {P : HarishChandraPair K g} {i : u →ₗ⁅ℂ⁆ g}

local notation "D" => (Dual ℝ X × Dual ℝ X)

omit [Finite ι] [R.IsCrystallographic] [R.IsRootSystem] [IsKilling ℂ s] [t.IsCartanSubalgebra] in
/-- Any simple representative on the split directions is an isometry
of the induced form on the split Cartan.

Blueprint: unitary_shimura.compatible_cartans
-/
theorem split_representative_isometry
    (j : s →ₗ⁅ℂ⁆ g) (hi : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (Z : D → t) {A : D → g} (hZ : ∀ y, j (Z y) = A y)
    (l : ι) {k : K} (hk : ∀ z, P.adjoint k (A z) =
      A (splitPull R (RootPairing.weylGroup.ofIdx R l) z)) (x y : Dual ℝ X) :
    traceForm ℂ t s (Z (splitPull R (RootPairing.weylGroup.ofIdx R l) (x,0)))
      (Z (splitPull R (RootPairing.weylGroup.ofIdx R l) (y,0))) =
        traceForm ℂ t s (Z (x,0)) (Z (y,0)) := by
  have := P.finite
  have ht (X Y : t) : traceForm ℂ t s X Y = killingForm ℂ g (j X) (j Y) :=
    (ideal_killing j hi hj _ _).symm
  rw [ht,ht,hZ,hZ,hZ,hZ,← hk,← hk,
    Osborne.killing_transport,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]

omit [Finite ι] [R.IsCrystallographic] [R.IsRootSystem] [IsKilling ℂ s] [t.IsCartanSubalgebra] in
/-- A simple representative in the minimal wall Levi is an isometry
of the induced form on the split Cartan.

Blueprint: unitary_shimura.compatible_cartans
-/
theorem split_reflection_isometry
    (j : s →ₗ⁅ℂ⁆ g) (hi : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (Z : D → t) {A : D → g} {r : D → ℂ} (hZ : ∀ y, j (Z y) = A y)
    (l : ι) (W : MinimalWallLevi.{w} P i A r
      (splitPull R (RootPairing.weylGroup.ofIdx R l))) (x y : Dual ℝ X) :
    traceForm ℂ t s (Z (splitPull R (RootPairing.weylGroup.ofIdx R l) (x,0)))
      (Z (splitPull R (RootPairing.weylGroup.ofIdx R l) (y,0))) =
        traceForm ℂ t s (Z (x,0)) (Z (y,0)) := by
  exact split_representative_isometry (R := R) (P := P) j hi hj Z hZ l W.representative x y

set_option maxHeartbeats 2800000 in
/-- The minimal Levi and its representatives give the restricted
reflection isometries and the required orthogonal decomposition.

Blueprint: unitary_shimura.compatible_cartans
-/
theorem IsCorootProjection.of_compatible_cartans
    (j : s →ₗ⁅ℂ⁆ g) (hi : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (B : (IsKilling.rootSystem t).Base)
    (Z : Dual ℝ X × Dual ℝ X → t)
    (ha : ∀ y z, Z (y-z,0) = Z (y,0) - Z (z,0))
    (hc : ∀ (r : ℝ) y, Z (r • y,0) = (r : ℂ) • Z (y,0))
    (hp : ∀ k ∈ B.support, (∀ y, k.val (Z (y,0)) = 0) ∨
      ∃ i, b.IsPos i ∧ ∃ a : ℝ, 0 ≤ a ∧
        ∀ y, k.val (Z (y,0)) = (↑(a * y (R.root i)) : ℂ))
    (he : ∀ i : b.support, ∃ k : t.root, ∀ y, k.val (Z (y,0)) = (y (R.root i) : ℂ))
    (h : ∀ H : t, ∃ W : t, (∃ U, j W = P.embedding U) ∧
      ∃ x y, H = W + Z (x,0) + Complex.I • Z (y,0))
    {A : D → g} {r : D → ℂ} (hZ : ∀ y, j (Z y) = A y)
    (hw : ∀ l : b.support, Nonempty (MinimalWallLevi.{w} P i A r
      (splitPull R (RootPairing.weylGroup.ofIdx R l)))) :
    IsCorootProjection b B Z {H | ∃ U, j H = P.embedding U} := by
  have := P.finite
  have ht (X Y : t) : traceForm ℂ t s X Y = killingForm ℂ g (j X) (j Y) :=
    (ideal_killing j hi hj _ _).symm
  have hs (l : b.support) (x y : Dual ℝ X) :
      traceForm ℂ t s (Z (splitPull R (RootPairing.weylGroup.ofIdx R l) (x,0)))
        (Z (splitPull R (RootPairing.weylGroup.ofIdx R l) (y,0))) =
          traceForm ℂ t s (Z (x,0)) (Z (y,0)) := by
    obtain ⟨W⟩ := hw l
    exact split_reflection_isometry (R := R) j hi hj Z hZ l W x y
  refine of_restriction (b := b) B Z _ ha hc hp he hs ?_
  have hz : Z (0,0) = 0 := by simpa only [sub_self] using ha 0 0
  intro H hH
  refine compact_cartan_orthogonal b (fun y ↦ Z (y,0)) {H | ∃ U, j H = P.embedding U}
    (traceForm ℂ t s) hz h ?_ ?_ H (fun y ↦ (traceForm_comm ℂ t s _ _).trans (hH y))
  · rintro l V ⟨U,hu⟩
    obtain ⟨W⟩ := hw l
    rw [ht,hu,hZ]
    exact W.compact _ _
  intro l
  obtain ⟨d,hd,he'⟩ := restricted_length (b := b) B Z hp he l
  refine ⟨d,hd,fun y ↦ ?_⟩
  have hp' := split_coroot_dual R l Z (traceForm ℂ t s) ha hc (hs l) y
  rw [he'] at hp'
  exact hp'

end Langlands.RealCoveringGroups.StandardIntegral
