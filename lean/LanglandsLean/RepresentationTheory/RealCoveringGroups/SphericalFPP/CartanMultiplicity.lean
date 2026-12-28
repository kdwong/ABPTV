import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity
import Mathlib.Algebra.Lie.Killing
import Mathlib.Tactic

/-! # The Cartan embedding in the original spherical compact multiplicity

The embedding sends H to the functional X ↦ κ(H,X), where κ is the Killing
form. The inducing subgroup fixes the Cartan pointwise. Every compact action
preserves the Lie bracket and hence the Killing form. The target is the
existing CompactMultiplicity, not a replacement space of fixed vectors.
This is a constituent of task 11 in the fixed proof inventory.
-/

noncomputable section

open LieAlgebra Representation

namespace Langlands.RealCoveringGroups

variable {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [IsKilling ℂ L]

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
/-- A representation acting by Lie automorphisms preserves the Killing form. -/
theorem killingForm_representation_apply
    (K : Type*) [Group K] (ρ : Representation ℂ K L)
    (hbracket : ∀ k x y, ρ k ⁅x,y⁆ = ⁅ρ k x, ρ k y⁆)
    (k : K) (x y : L) :
    killingForm ℂ L (ρ k x) (ρ k y) = killingForm ℂ L x y := by
  let e : L ≃ₗ⁅ℂ⁆ L :=
    { ρ k with
      invFun := ρ k⁻¹
      left_inv := fun x ↦ by change (ρ k⁻¹ * ρ k) x = x; simp
      right_inv := fun x ↦ by change (ρ k * ρ k⁻¹) x = x; simp
      map_lie' := fun {x y} ↦ hbracket k x y }
  exact killingForm_of_equiv_apply e x y

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℂ L] in
/-- The Killing form embeds the Cartan into Hom_M(g_C,1), with its literal
functional values. This construction applies to the entire compact adjoint
representation and does not require it to be irreducible or petite. -/
theorem exists_cartan_compact_multiplicity_embedding
    (A K : Subgroup G) (a : LieSubalgebra ℂ L)
    (ρ : Representation ℂ K L)
    (hbracket : ∀ k x y, ρ k ⁅x,y⁆ = ⁅ρ k x, ρ k y⁆)
    (hfix : ∀ m : ↥(A ⊓ K), ∀ H : a,
      ρ (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K) m) (H : L) = (H : L)) :
    ∃ j : a →ₗ[ℂ] CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ,
      Function.Injective j ∧ ∀ H X, j H X = killingForm ℂ L (H : L) X := by
  let iM := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
  have hkill (k : K) (x y : L) :
      killingForm ℂ L (ρ k x) (ρ k y) = killingForm ℂ L x y := by
    exact killingForm_representation_apply K ρ hbracket k x y
  let f (H : a) : CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ :=
    { toLinearMap := (killingForm ℂ L) (H : L)
      isIntertwining' := fun m ↦ by
        ext X
        change killingForm ℂ L (H : L) (ρ (iM m) X) = killingForm ℂ L (H : L) X
        have h := hkill (iM m) (H : L) X
        rw [hfix m H] at h
        exact h }
  let j : a →ₗ[ℂ] CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ :=
    { toFun := f
      map_add' := fun H H' ↦ by
        ext X
        change killingForm ℂ L ((H : L) + (H' : L)) X =
          killingForm ℂ L (H : L) X + killingForm ℂ L (H' : L) X
        simp only [map_add, LinearMap.add_apply]
      map_smul' := fun z H ↦ by
        ext X
        change killingForm ℂ L (z • (H : L)) X = z • killingForm ℂ L (H : L) X
        simp only [map_smul, LinearMap.smul_apply] }
  refine ⟨j, ?_, fun _ _ ↦ rfl⟩
  intro H H' heq
  apply Subtype.ext
  have hz : (killingForm ℂ L) ((H : L) - (H' : L)) = 0 := by
    ext X
    have h := congrArg (fun u ↦ u X) heq
    change killingForm ℂ L (H : L) X = killingForm ℂ L (H' : L) X at h
    simp only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, h, sub_self]
  have hker : (H : L) - (H' : L) ∈ LinearMap.ker (killingForm ℂ L) := hz
  rw [IsKilling.ker_killingForm_eq_bot] at hker
  exact sub_eq_zero.mp hker

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
/-- The Cartan embedding intertwines the literal normalizer action with
the original Weyl action on CompactMultiplicity, with its contravariant
convention. No isomorphism of replacement multiplicity spaces is used. -/
theorem cartan_compact_multiplicity_normalizer_action
    (A K : Subgroup G) (a : LieSubalgebra ℂ L)
    (ρ : Representation ℂ K L)
    (hbracket : ∀ k x y, ρ k ⁅x,y⁆ = ⁅ρ k x, ρ k y⁆)
    (j : a →ₗ[ℂ] CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ)
    (hj : ∀ H X, j H X = killingForm ℂ L (H : L) X)
    (n : ↥(K ⊓ Subgroup.normalizer A)) (H H' : a)
    (hn : ρ (Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K) n)
      (H : L) = (H' : L)) :
    compactMultiplicityRepresentation (μ := ρ)
      (trivial_comp_cartan_inclusion A K) (QuotientGroup.mk n) (j H) = j H' := by
  let iN := Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)
  ext X
  change j H (ρ (iN n⁻¹) X) = j H' X
  rw [hj, hj, ← hn]
  have he := killingForm_representation_apply K ρ hbracket (iN n)
    (H : L) (ρ (iN n⁻¹) X)
  have hc : ρ (iN n) (ρ (iN n⁻¹) X) = X := by
    change (ρ (iN n) * ρ (iN n⁻¹)) X = X
    simp [← map_mul]
  rw [hc] at he
  exact he.symm

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_cartan_compact_multiplicity_embedding
#print axioms Langlands.RealCoveringGroups.cartan_compact_multiplicity_normalizer_action
