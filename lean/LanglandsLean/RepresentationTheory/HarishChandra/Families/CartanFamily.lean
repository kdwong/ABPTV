import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CartanOrbit

/-! # Affine Cartan weights determined by a single form in each fibre -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra LieModule
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s V : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [AddCommGroup V] [Module ℂ V] (h : LieSubalgebra ℂ s) [h.IsCartanSubalgebra]
  (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)

local notation "P" => IsKilling.rootSystem h

include hreg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- One affine weight determines the finite affine list of all positive Cartan forms.

Blueprint: harish_chandra.cartan_family
-/
theorem cartan_family (σ : ℂ → s →ₗ⁅ℂ⁆ End ℂ V)
    {D : Set ℂ} (hc : ∀ z ∈ D, ∀ u : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
      ∃ c : ℂ, ∀ v, UniversalEnvelopingAlgebra.lift ℂ (σ z) u.val v = c • v)
    (ψ ζ : Dual ℂ h) (he : ∀ z ∈ D, ∃ g : Dual ℂ V, g ≠ 0 ∧
      (∀ X : positiveRootSubalgebra h H, ∀ v, g (σ z X v) = 0) ∧
      ∀ X : h, ∀ v, g (σ z X v) = (ψ X + z * ζ X) • g v) :
    ∃ r : (P).weylGroup → Dual ℂ h, ∀ z ∈ D, ∀ (χ : h →ₗ⁅ℂ⁆ ℂ) (f : Dual ℂ V),
      f ≠ 0 → (∀ X : positiveRootSubalgebra h H, ∀ v, f (σ z X v) = 0) →
      (∀ X : h, ∀ v, f (σ z X v) = χ X • f v) →
      ∃ w : (P).weylGroup, ∀ X, χ X = r w X + z * (RootPairing.Equiv.weightEquiv P P w.1 ζ) X := by
  let ρ : Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : h.root ↦ 0 < (α.1 H).re), (P).root α
  refine ⟨fun w ↦ RootPairing.Equiv.weightEquiv P P w.1 (ψ - ρ) + ρ,
    fun z hz χ f hf hf' hχ ↦ ?_⟩
  obtain ⟨g,hg,hg',hψ⟩ := he z hz
  let a := ψ + z • ζ
  let ξ : h →ₗ⁅ℂ⁆ ℂ := ⟨a,fun {X Y} ↦ by
    change a ⁅X,Y⁆ = ⁅a X,a Y⁆
    rw [trivial_lie_zero,map_zero,Ring.lie_def,mul_comm,sub_self]⟩
  obtain ⟨w,hw⟩ := cartan_orbit h H hreg (σ z) (hc z hz) χ ξ f g hf hg hf' hg' hχ hψ
  change χ.toLinearMap - ρ = RootPairing.Equiv.weightEquiv P P w.1 (ψ + z • ζ - ρ) at hw
  rw [add_sub_right_comm,map_add,map_smul,sub_eq_iff_eq_add] at hw
  refine ⟨w,fun X ↦ ?_⟩
  have hh := LinearMap.congr_fun hw X
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,add_right_comm] at hh
  exact hh

end Langlands.HarishChandra.Jacquet
