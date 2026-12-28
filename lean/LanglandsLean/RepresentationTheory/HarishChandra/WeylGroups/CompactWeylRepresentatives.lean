import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingWeyl

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Products of compact representatives of root reflections realize the Weyl
action of a split Cartan over a field of characteristic zero.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_compact_representative_of_split_weylGroup
    {R g K : Type*} [Field R] [CharZero R] [LieRing g] [LieAlgebra R g] [Module.Finite R g]
    [IsKilling R g] [Group K]
    (h : LieSubalgebra R g) [h.IsCartanSubalgebra] [IsTriangularizable R h g]
    (r : K → g ≃ₗ⁅R⁆ g)
    (h1 : ∀ X, r 1 X = X) (hm : ∀ t s X, r (t * s) X = r t (r s X))
    (hr : ∀ i : h.root, ∃ t : K, ∀ Y : h,
      r t (Y : g) = (Y : g) - i.1 Y • (IsKilling.coroot i.1 : g))
    (w : (IsKilling.rootSystem h).weylGroup) :
    ∃ t : K, ∀ Y : h,
      (RootPairing.Equiv.coweightEquiv
        (IsKilling.rootSystem h) (IsKilling.rootSystem h) w.1 Y : g) = r t (Y : g) := by
  let P := IsKilling.rootSystem h
  let W (u : RootPairing.Aut P) := RootPairing.Equiv.coweightEquiv P P u⁻¹
  have hWm (u v : RootPairing.Aut P) : W (u * v) = W u * W v := by
    change MulOpposite.unop (RootPairing.Equiv.coweightHom P ((u * v)⁻¹)) =
      MulOpposite.unop (RootPairing.Equiv.coweightHom P u⁻¹) *
        MulOpposite.unop (RootPairing.Equiv.coweightHom P v⁻¹)
    rw [mul_inv_rev, map_mul, MulOpposite.unop_mul]
  have hlift (u : P.weylGroup) : ∃ t : K, ∀ Y : h, (W u.1 Y : g) = r t (Y : g) := by
    refine RootPairing.weylGroup.induction P (pred := fun a _ ↦
      ∃ t : K, ∀ Y : h, (W a Y : g) = r t (Y : g)) ?_ ?_ ?_ u.2
    · intro i
      obtain ⟨t, ht⟩ := hr i
      refine ⟨t, fun Y ↦ ?_⟩
      change (RootPairing.Equiv.coweightEquiv P P (RootPairing.Equiv.reflection P i)⁻¹ Y : g) = r t (Y : g)
      rw [RootPairing.Equiv.reflection_inv, RootPairing.Equiv.reflection_coweightEquiv,
        P.coreflection_apply, ht]
      rfl
    · refine ⟨1, fun Y ↦ ?_⟩
      change (RootPairing.Equiv.coweightEquiv P P (1 : RootPairing.Aut P)⁻¹ Y : g) = r 1 (Y : g)
      rw [inv_one, h1]
      rfl
    · rintro u v _ _ ⟨t, ht⟩ ⟨s, hs⟩
      refine ⟨t * s, fun Y ↦ ?_⟩
      rw [hWm, LinearEquiv.mul_apply, ht, hs, hm]
  obtain ⟨t, ht⟩ := hlift w⁻¹
  refine ⟨t, fun Y ↦ ?_⟩
  simpa only [W, Subgroup.coe_inv, inv_inv] using ht Y

set_option backward.isDefEq.respectTransparency false in
/-- Products of compact representatives of root reflections realize the full
Weyl action on the Cartan subalgebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_compact_representative_of_weylGroup
    {g K : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    [IsKilling ℂ g] [Group K]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (r : K → g ≃ₗ⁅ℂ⁆ g)
    (h1 : ∀ X, r 1 X = X) (hm : ∀ t s X, r (t * s) X = r t (r s X))
    (hr : ∀ i : h.root, ∃ t : K, ∀ Y : h,
      r t (Y : g) = (Y : g) - i.1 Y • (IsKilling.coroot i.1 : g))
    (w : (IsKilling.rootSystem h).weylGroup) :
    ∃ t : K, ∀ Y : h,
      (RootPairing.Equiv.coweightEquiv
        (IsKilling.rootSystem h) (IsKilling.rootSystem h) w.1 Y : g) = r t (Y : g) :=
  exists_compact_representative_of_split_weylGroup h r h1 hm hr w

end Langlands.RealCoveringGroups
