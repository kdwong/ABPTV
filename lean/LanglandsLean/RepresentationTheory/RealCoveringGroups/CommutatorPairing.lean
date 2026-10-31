import RealCoveringGroup.Groups.DoubleCover
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The commutator pairing of a central double cover

For Jiajun Ma's `RealCoveringGroup.AlgebraicDoubleCover G E`, with abelian base `G`,
the commutator of two lifts defines a pairing with values in the kernel. Its radical
is the image of the center of `E`.

## Knowledge base

The home node is `unitary_shimura.central_cover_pairing`, in the topic
`RepresentationTheory.RealCoveringGroups`. No topological or finiteness assumptions
are imposed. The kernel subtype is the subgroup `C.proj.ker`, with its inherited group law.
-/

namespace Langlands.RealCoveringGroups

open scoped commutatorElement

variable {G E : Type*} [CommGroup G] [Group E]
variable (C : RealCoveringGroup.AlgebraicDoubleCover G E)

private theorem commutator_mem_ker (a b : E) : ⁅a, b⁆ ∈ C.proj.ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

include C in
private theorem commutator_mem_center (a b : E) : ⁅a, b⁆ ∈ Subgroup.center E := by
  have h : C.proj ⁅a, b⁆ = 1 := commutator_mem_ker C a b
  rcases (C.kernel_iff ⁅a, b⁆).mp h with h | h
  · rw [h]
    exact (Subgroup.center E).one_mem
  · rw [h, Subgroup.mem_center_iff]
    exact fun x ↦ (C.z_central x).symm

include C in
private theorem commutator_mul_left (a b c : E) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  calc
    ⁅a * b, c⁆ = ⁅b, c⁆ * ⁅a, c⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul,
        ← ((commutator_mem_center C b c).comm a).eq]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = ⁅a, c⁆ * ⁅b, c⁆ := ((commutator_mem_center C b c).comm _).eq

include C in
private theorem commutator_mul_right (a b c : E) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a, b⁆ b ⁅a, c⁆,
    ← ((commutator_mem_center C a c).comm b).eq]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

private theorem commutator_z_mul_left (a b : E) : ⁅C.z * a, b⁆ = ⁅a, b⁆ := by
  rw [commutator_mul_left C,
    (show Commute C.z b from C.z_central b).commutator_eq, one_mul]

private theorem commutator_z_mul_right (a b : E) : ⁅a, C.z * b⁆ = ⁅a, b⁆ := by
  rw [commutator_mul_right C,
    (show Commute a C.z from (C.z_central a).symm).commutator_eq, one_mul]

/-- The commutator of two lifts is independent of both choices of lifts.

Blueprint: unitary_shimura.central_cover_pairing
-/
theorem commutator_eq_of_proj_eq {a a' b b' : E}
    (ha : C.proj a = C.proj a') (hb : C.proj b = C.proj b') : ⁅a, b⁆ = ⁅a', b'⁆ := by
  rcases (C.same_fibre_iff a a').mp ha with ha | ha <;>
    rcases (C.same_fibre_iff b b').mp hb with hb | hb <;>
    simp only [ha, hb, commutator_z_mul_left C, commutator_z_mul_right C]

/-- The commutator pairing is `b(x,y) = [x̃,ỹ] ∈ ker(proj)`, where `x̃,ỹ` are lifts.

Blueprint: unitary_shimura.central_cover_pairing
-/
noncomputable def commutatorPairing (x y : G) : C.proj.ker :=
  ⟨⁅Classical.choose (C.surjective x), Classical.choose (C.surjective y)⁆,
    commutator_mem_ker C _ _⟩

/-- Evaluation of the pairing on the projections of any two lifts.

Blueprint: unitary_shimura.central_cover_pairing
-/
theorem commutatorPairing_apply_proj (a b : E) :
    (commutatorPairing C (C.proj a) (C.proj b) : E) = ⁅a, b⁆ := by
  exact commutator_eq_of_proj_eq C
    (Classical.choose_spec (C.surjective (C.proj a)))
    (Classical.choose_spec (C.surjective (C.proj b)))

/-- The pairing is multiplicative in its first argument.

Blueprint: unitary_shimura.central_cover_pairing
-/
theorem commutatorPairing_mul_left (x y z : G) :
    commutatorPairing C (x * y) z = commutatorPairing C x z * commutatorPairing C y z := by
  obtain ⟨a, rfl⟩ := C.surjective x
  obtain ⟨b, rfl⟩ := C.surjective y
  obtain ⟨c, rfl⟩ := C.surjective z
  apply Subtype.ext
  change (commutatorPairing C (C.proj a * C.proj b) (C.proj c) : E) =
    (commutatorPairing C (C.proj a) (C.proj c) : E) *
      (commutatorPairing C (C.proj b) (C.proj c) : E)
  rw [← map_mul, commutatorPairing_apply_proj, commutatorPairing_apply_proj,
    commutatorPairing_apply_proj]
  exact commutator_mul_left C a b c

/-- The pairing is multiplicative in its second argument.

Blueprint: unitary_shimura.central_cover_pairing
-/
theorem commutatorPairing_mul_right (x y z : G) :
    commutatorPairing C x (y * z) = commutatorPairing C x y * commutatorPairing C x z := by
  obtain ⟨a, rfl⟩ := C.surjective x
  obtain ⟨b, rfl⟩ := C.surjective y
  obtain ⟨c, rfl⟩ := C.surjective z
  apply Subtype.ext
  change (commutatorPairing C (C.proj a) (C.proj b * C.proj c) : E) =
    (commutatorPairing C (C.proj a) (C.proj b) : E) *
      (commutatorPairing C (C.proj a) (C.proj c) : E)
  rw [← map_mul, commutatorPairing_apply_proj, commutatorPairing_apply_proj,
    commutatorPairing_apply_proj]
  exact commutator_mul_right C a b c

/-- The pairing is alternating: `b(x,x) = 1` for every `x`.

Blueprint: unitary_shimura.central_cover_pairing
-/
@[simp] theorem commutatorPairing_self (x : G) : commutatorPairing C x x = 1 := by
  obtain ⟨a, rfl⟩ := C.surjective x
  apply Subtype.ext
  change (commutatorPairing C (C.proj a) (C.proj a) : E) = 1
  rw [commutatorPairing_apply_proj, commutatorElement_self]

@[simp] theorem commutatorPairing_one_left (x : G) : commutatorPairing C 1 x = 1 := by
  obtain ⟨a, rfl⟩ := C.surjective x
  apply Subtype.ext
  change (commutatorPairing C 1 (C.proj a) : E) = 1
  rw [← C.proj.map_one, commutatorPairing_apply_proj, commutatorElement_one_left]

/-- The radical is the subgroup `{x | ∀ y, b(x,y) = 1}` of the base group.

Blueprint: unitary_shimura.central_cover_pairing
-/
noncomputable def commutatorRadical : Subgroup G where
  carrier := {x | ∀ y, commutatorPairing C x y = 1}
  one_mem' := commutatorPairing_one_left C
  mul_mem' := by
    intro x y hx hy z
    rw [commutatorPairing_mul_left, hx z, hy z, one_mul]
  inv_mem' := by
    intro x hx y
    have h := commutatorPairing_mul_left C x⁻¹ x y
    simpa only [inv_mul_cancel, commutatorPairing_one_left, hx y, mul_one] using h.symm

/-- Membership in the radical means that the pairing vanishes against every base element. -/
@[simp] theorem mem_commutatorRadical (x : G) :
    x ∈ commutatorRadical C ↔ ∀ y, commutatorPairing C x y = 1 := Iff.rfl

/-- The image of the center of the covering group is exactly the radical of its pairing.

Blueprint: unitary_shimura.central_cover_pairing
-/
theorem map_center_eq_commutatorRadical :
    (Subgroup.center E).map C.proj = commutatorRadical C := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩ y
    obtain ⟨b, rfl⟩ := C.surjective y
    apply Subtype.ext
    change (commutatorPairing C (C.proj a) (C.proj b) : E) = 1
    rw [commutatorPairing_apply_proj]
    exact (ha.comm b).commutator_eq
  · intro hx
    obtain ⟨a, rfl⟩ := C.surjective x
    refine ⟨a, ?_, rfl⟩
    change a ∈ Subgroup.center E
    rw [Subgroup.mem_center_iff]
    intro b
    have h := congrArg (fun k : C.proj.ker ↦ (k : E)) (hx (C.proj b))
    change (commutatorPairing C (C.proj a) (C.proj b) : E) = 1 at h
    rw [commutatorPairing_apply_proj, commutatorElement_eq_one_iff_mul_comm] at h
    exact h.symm

/-- The full commutator-pairing lemma: evaluation using arbitrary lifts, multiplicativity
in both arguments, alternation, and the equality of the center's image with the radical.

Blueprint: unitary_shimura.central_cover_pairing
-/
theorem commutatorPairing_spec :
    (∀ (x y : G) (a b : E), C.proj a = x → C.proj b = y →
      (commutatorPairing C x y : E) = ⁅a, b⁆) ∧
    (∀ x y z, commutatorPairing C (x * y) z =
      commutatorPairing C x z * commutatorPairing C y z) ∧
    (∀ x y z, commutatorPairing C x (y * z) =
      commutatorPairing C x y * commutatorPairing C x z) ∧
    (∀ x, commutatorPairing C x x = 1) ∧
    (Subgroup.center E).map C.proj = commutatorRadical C := by
  refine ⟨?_, commutatorPairing_mul_left C, commutatorPairing_mul_right C,
    commutatorPairing_self C, map_center_eq_commutatorRadical C⟩
  intro x y a b ha hb
  rw [← ha, ← hb, commutatorPairing_apply_proj]

end Langlands.RealCoveringGroups
