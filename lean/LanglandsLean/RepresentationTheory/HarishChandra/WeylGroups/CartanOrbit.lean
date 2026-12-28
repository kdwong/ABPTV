import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousChevalleyLifting
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OneSidedHarishChandraProjection

/-! # Weyl orbits of ordinary Cartan weights -/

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
set_option maxHeartbeats 950000 in
/-- Two Cartan forms with the same scalar central action have conjugate shifted weights.

Blueprint: harish_chandra.cartan_orbit
-/
theorem cartan_orbit (σ : s →ₗ⁅ℂ⁆ End ℂ V)
    (hc : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
      ∃ c : ℂ, ∀ v, UniversalEnvelopingAlgebra.lift ℂ σ z.val v = c • v)
    (χ ψ : h →ₗ⁅ℂ⁆ ℂ) (f g : Dual ℂ V) (hf : f ≠ 0) (hg : g ≠ 0)
    (hf' : ∀ (X : positiveRootSubalgebra h H) v, f (σ (X : s) v) = 0)
    (hg' : ∀ (X : positiveRootSubalgebra h H) v, g (σ (X : s) v) = 0)
    (hχ : ∀ (X : h) v, f (σ (X : s) v) = χ X • f v)
    (hψ : ∀ (X : h) v, g (σ (X : s) v) = ψ X • g v) :
    let ρ : Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 H).re), (P).root α
    ∃ w : (P).weylGroup, χ.toLinearMap - ρ =
      RootPairing.Equiv.weightEquiv P P w.1 (ψ.toLinearMap - ρ) := by
  obtain ⟨p,hp,_⟩ := existsUnique_opposite_harishChandra_projection_positive h H hreg
  obtain ⟨_,_,_,_,_,he⟩ := opposite_harishChandra_surjective h H hreg p hp
  apply (he χ ψ).mp
  apply AlgHom.ext
  intro z
  obtain ⟨c,hc⟩ := hc z
  have ev (κ : h →ₗ⁅ℂ⁆ ℂ) (a : Dual ℂ V) (ha : a ≠ 0)
      (hn : ∀ (X : positiveRootSubalgebra h H) v, a (σ (X : s) v) = 0)
      (ht : ∀ (X : h) v, a (σ (X : s) v) = κ X • a v) :
      UniversalEnvelopingAlgebra.lift ℂ κ (p z) = c := by
    apply smul_left_injective ℂ ha
    refine LinearMap.ext fun v ↦ ?_
    have hh := enveloping_evaluation_of_positive_congruence h _ σ a κ hn ht _ _ (hp z) v
    rw [hc,map_smul] at hh
    exact hh.symm
  exact (ev χ f hf hf' hχ).trans (ev ψ g hg hg' hψ).symm

end Langlands.HarishChandra.Jacquet
