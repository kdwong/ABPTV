import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Extending a lattice commutator formula from generators

This is only the bilinear extension step. Identification of the actual Cartan
with the lattice quotient and the formula on root endpoints remain separate inputs.
-/

namespace Langlands.RealCoveringGroups

open scoped commutatorElement

variable {L G E : Type*} [AddCommGroup L] [CommGroup G] [Group E]

/-- A commutator formula on additive lattice generators determines all lifted
commutators. No identification of the original Cartan with a lattice quotient
is asserted here. -/
theorem commutatorElement_lattice_of_generators
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (q : Multiplicative L →* G) (B : LinearMap.BilinForm ℤ L)
    (s : Set L) (hs : AddSubgroup.closure s = ⊤)
    (hgen : ∀ x ∈ s, ∀ y ∈ s,
      (commutatorPairing C (q (Multiplicative.ofAdd x))
        (q (Multiplicative.ofAdd y)) : E) = C.z ^ B x y)
    (x y : L) (a b : E)
    (ha : C.proj a = q (Multiplicative.ofAdd x))
    (hb : C.proj b = q (Multiplicative.ofAdd y)) :
    ⁅a, b⁆ = C.z ^ B x y := by
  let f (u v : L) : E := commutatorPairing C
    (q (Multiplicative.ofAdd u)) (q (Multiplicative.ofAdd v))
  have hfadd₁ (u v w : L) : f (u + v) w = f u w * f v w := by
    simp only [f, ofAdd_add, map_mul, commutatorPairing_mul_left,
      Subgroup.coe_mul]
  have hfadd₂ (u v w : L) : f u (v + w) = f u v * f u w := by
    simp only [f, ofAdd_add, map_mul, commutatorPairing_mul_right,
      Subgroup.coe_mul]
  have hfzero₁ (u : L) : f 0 u = 1 := by
    simp [f]
  have hfzero₂ (u : L) : f u 0 = 1 := by
    simp only [f, ofAdd_zero, map_one]
    obtain ⟨v, hv⟩ := C.surjective (q (Multiplicative.ofAdd u))
    rw [← hv, ← C.proj.map_one, commutatorPairing_apply_proj]
    simp
  have hformula (u v : L) : f u v = C.z ^ B u v := by
    have hu : u ∈ AddSubgroup.closure s := by rw [hs]; trivial
    have hv : v ∈ AddSubgroup.closure s := by rw [hs]; trivial
    refine AddSubgroup.closure_induction₂
      (p := fun u v _ _ ↦ f u v = C.z ^ B u v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
    · intro u v hu hv
      exact hgen u hu v hv
    · intro u _
      simp [hfzero₁]
    · intro u _
      simp [hfzero₂]
    · intro u v w _ _ _ hu hv
      rw [hfadd₁, hu, hv, map_add, LinearMap.add_apply, zpow_add]
    · intro v w u _ _ _ hv hw
      rw [hfadd₂, hv, hw, map_add, zpow_add]
    · intro u v _ _ huv
      have h := hfadd₁ (-u) u v
      rw [neg_add_cancel, hfzero₁, huv] at h
      have he : f (-u) v = (C.z ^ B u v)⁻¹ := eq_inv_of_mul_eq_one_left h.symm
      simpa using he
    · intro u v _ _ huv
      have h := hfadd₂ u (-v) v
      rw [neg_add_cancel, hfzero₂, huv] at h
      have he : f u (-v) = (C.z ^ B u v)⁻¹ := eq_inv_of_mul_eq_one_left h.symm
      simpa using he
  rw [← commutatorPairing_apply_proj C a b, ha, hb]
  exact hformula x y

end Langlands.RealCoveringGroups

