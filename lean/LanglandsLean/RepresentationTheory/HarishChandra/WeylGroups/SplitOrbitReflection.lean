import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootDominance
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.SplitSlopeMaximum
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexDominant
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement

/-! # Restriction of Weyl conjugates in a collection stable under reflections -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}

local notation "D" => (Dual ℝ X × Dual ℝ X)

open LieAlgebra HarishChandra

variable [R.IsRootSystem] {J : Set ι} {ζ : X}
  {s : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

local notation "Φ" => IsKilling.rootSystem t

set_option maxHeartbeats 1700000 in
/-- The orbit assertion is required only on the reflection-stable collection.

Blueprint: unitary_shimura.split_orbit_reflection
-/
theorem split_orbit_of_reflection {B : (Φ).Base} {Z : D → t} {U : Set t}
    (hp : IsCorootProjection b B Z U) (μ : Dual ℂ t) (hμ : ∀ X ∈ U, μ X = 0)
    (hζ : IsParabolicallyPositive R b J (R.toLinearMap ζ))
    (he : ∀ y, μ (Z y) = splitValue y ζ)
    (Q : (D → ℂ) → Prop)
    (hs : ∀ i : b.support, ∀ f, Q f →
      Q (fun y ↦ f (splitPull R (RootPairing.weylGroup.ofIdx R i) y)))
    (hw : ∀ f, Q f → ∃ w : (Φ).weylGroup,
      (∀ X ∈ U, (w • μ) X = 0) ∧ ∀ y, f y = (w • μ) (Z y))
    (f : D → ℂ) (hf : Q f) :
    ∃ v : R.weylGroup, ∀ y, f y = splitValue y (v • ζ) := by
  have ha (g : D → ℂ) (hg : Q g) (y y') : g (y-y',0) = g (y,0) - g (y',0) := by
    obtain ⟨w,_,hg'⟩ := hw g hg
    rw [hg',hp.sub,map_sub,hg',hg']
  obtain ⟨v,hv,hmax⟩ := split_slope_maximum b Q hs ha f hf
  obtain ⟨w,hk,hf'⟩ := hw _ hv
  have hpos (i : b.support) :
      ∃ a : ℝ, 0 ≤ a ∧ μ (Z (R.coroot' i,0)) = (a : ℂ) :=
    ⟨R.coroot' i ζ,hζ.simple i i.property,(he _).trans (splitValue_real _ _)⟩
  have hpos' (i : b.support) : 0 ≤ ((w • μ) (Z (R.coroot' i,0))).re := by
    rw [← hf']
    exact hmax i
  have hfull : w • μ = μ :=
    complex_dominant_eq B μ w (hp.dominant μ hμ hpos) (hp.dominant_re _ hk hpos')
  refine ⟨v⁻¹,fun y ↦ ?_⟩
  have h := hf' (splitPull R v⁻¹ y)
  rw [← splitPull_mul,inv_mul_cancel,splitPull_one,hfull,he,splitValue_pull] at h
  exact h

end Langlands.RealCoveringGroups.StandardIntegral
