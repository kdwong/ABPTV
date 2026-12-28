import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.LocallyNilpotentWeightReflection
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.RootSystem
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-!
# Weyl invariance of the weight set

Local nilpotence on the positive and negative simple root spaces makes the Cartan weight set invariant under the full Weyl group.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Local nilpotence on the positive and negative simple root spaces makes the Cartan weight set invariant under the full Weyl group.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_weyl_weight_of_locallyNilpotent_simple_root_spaces
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem h).Base)
    (hN : ∀ (i : b.support) (X : g),
      (X ∈ rootSpace h (i.1.1 : h → ℂ) ∨ X ∈ rootSpace h (-(i.1.1 : h → ℂ))) →
        ∀ v : V, ∃ n : ℕ, (toEnd ℂ g V X ^ n) v = 0)
    (w : (IsKilling.rootSystem h).weylGroup)
    (ξ : Module.Dual ℂ h) (v : V) (hv : v ≠ 0)
    (hξ : ∀ Y : h, ⁅(Y : g), v⁆ = ξ Y • v) :
    ∃ u : V, u ≠ 0 ∧ ∀ Y : h,
      ⁅(Y : g), u⁆ = (RootPairing.Equiv.weightHom (IsKilling.rootSystem h) w.1 ξ) Y • u := by
  let P := IsKilling.rootSystem h
  let Occurs (η : Module.Dual ℂ h) : Prop :=
    ∃ u : V, u ≠ 0 ∧ ∀ Y : h, ⁅(Y : g), u⁆ = η Y • u
  have hs (i : b.support) (η : Module.Dual ℂ h) (hη : Occurs η) :
      Occurs (RootPairing.Equiv.weightHom P (RootPairing.weylGroup.ofIdx P i.1).1 η) := by
    obtain ⟨z, hz, hzη⟩ := hη
    let a : h.root := i.1
    let α : Module.Dual ℂ h := a.1
    let H := IsKilling.coroot a.1
    have hα := h.isNonZero_coe_root a
    obtain ⟨Y, E, F, t, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    have he : Y = (H : g) := t.h_eq_coroot hα hE hF
    have ht : IsSl2Triple (H : g) E F := he ▸ t
    have hEa (T : h) : ⁅(T : g), E⁆ = α T • E :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hE T
    have hFa (T : h) : ⁅(T : g), F⁆ = (-α T) • F :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hF T
    obtain ⟨u, hu, huη⟩ := exists_reflected_weight_of_locallyNilpotent_root_operators
      h H E F ht α η (IsKilling.root_apply_coroot hα) hEa hFa
      (hN i E (Or.inl hE)) (hN i F (Or.inr hF)) z hz hzη
    refine ⟨u, hu, fun T ↦ ?_⟩
    change ⁅(T : g), u⁆ = ((RootPairing.Equiv.reflection P a).weightEquiv P P η) T • u
    rw [RootPairing.Equiv.reflection_weightEquiv, P.reflection_apply]
    exact huη T
  have hw (w : P.weylGroup) (η : Module.Dual ℂ h) (hη : Occurs η) :
      Occurs (RootPairing.Equiv.weightHom P w.1 η) := by
    obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
    induction l with
    | nil => simpa using hη
    | cons i l ih =>
      rw [TauCeti.wordProd_cons]
      change Occurs (RootPairing.Equiv.weightHom P
        ((RootPairing.weylGroup.ofIdx P i.1).1 * (TauCeti.wordProd P b l).1) η)
      rw [map_mul]
      exact hs i _ ih
  exact hw w ξ ⟨v, hv, hξ⟩

end Langlands.RealCoveringGroups
