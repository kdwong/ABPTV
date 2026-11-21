import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeRadical

/-!
# The center of a double cover with a lattice commutator

For a central double cover of `L / 2L`, whose commutator on lifts of `x,y` is
`z ^ B x y`, the image of the center is the radical of the reduced form, hence
`(L ∩ 2L*) / 2L`. The commutator formula is an explicit hypothesis.

## Knowledge base

The home node is `unitary_shimura.lattice_radical`, in the topic
`RepresentationTheory.RealCoveringGroups`.

## Conversions

`Multiplicative` writes the additive quotient `L / 2L` multiplicatively when it is
the base of `AlgebraicDoubleCover`. It changes neither the elements nor the group
law. `AddSubgroup.toSubgroup` makes the same conversion for the radical.
-/

namespace Langlands.RealCoveringGroups

open LinearMap (BilinForm)
open scoped Pointwise TensorProduct commutatorElement

variable {L E : Type*} [AddCommGroup L] [Group E]
variable (B : BilinForm ℤ L)
variable (C : RealCoveringGroup.AlgebraicDoubleCover
  (Multiplicative (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L))) E)

private theorem kernel_zpow_eq_one_iff (n : ℤ) : C.z ^ n = 1 ↔ (2 : ℤ) ∣ n := by
  have hz : orderOf C.z = 2 :=
    orderOf_eq_prime (by simpa only [pow_two] using C.z_mul_z) C.z_ne_one
  rw [← orderOf_dvd_iff_zpow_eq_one, hz]
  rfl

/-- If the commutator of lifts is `z ^ B(x,y)`, the center projects onto the radical
of the reduction of `B` modulo two.

Blueprint: unitary_shimura.lattice_radical
-/
theorem map_center_eq_modTwoBilinForm_ker
    (hcomm : ∀ (x y : L) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ B x y) :
    (Subgroup.center E).map C.proj = (modTwoBilinForm B).ker.toAddSubgroup.toSubgroup := by
  have hp (x y : L) :
      (commutatorPairing C (Multiplicative.ofAdd (Submodule.Quotient.mk x))
        (Multiplicative.ofAdd (Submodule.Quotient.mk y)) : E) = C.z ^ B x y := by
    obtain ⟨a, ha⟩ := C.surjective (Multiplicative.ofAdd (Submodule.Quotient.mk x))
    obtain ⟨b, hb⟩ := C.surjective (Multiplicative.ofAdd (Submodule.Quotient.mk y))
    rw [← ha, ← hb, commutatorPairing_apply_proj]
    exact hcomm x y a b ha hb
  rw [map_center_eq_commutatorRadical]
  apply Subgroup.ext
  intro q
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q.toAdd
  have hq : q = Multiplicative.ofAdd (Submodule.Quotient.mk x) :=
    congrArg Multiplicative.ofAdd hx.symm
  subst q
  change (∀ r, commutatorPairing C (Multiplicative.ofAdd (Submodule.Quotient.mk x)) r = 1) ↔
    Submodule.Quotient.mk x ∈ (modTwoBilinForm B).ker
  rw [mk_mem_modTwoBilinForm_ker]
  constructor
  · intro h y
    have hy := congrArg (fun k : C.proj.ker ↦ (k : E))
      (h (Multiplicative.ofAdd (Submodule.Quotient.mk y)))
    exact (kernel_zpow_eq_one_iff C (B x y)).mp ((hp x y).symm.trans hy)
  · intro h r
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ r.toAdd
    have hr : r = Multiplicative.ofAdd (Submodule.Quotient.mk y) :=
      congrArg Multiplicative.ofAdd hy.symm
    subst r
    apply Subtype.ext
    exact (hp x y).trans ((kernel_zpow_eq_one_iff C (B x y)).mpr (h y))

/-- Under the prescribed commutator formula, the image of the center is
`(L ∩ 2L*) / 2L`, as a subgroup of the original quotient.

Blueprint: unitary_shimura.lattice_radical
-/
theorem map_center_eq_lattice_inter_dual
    (hcomm : ∀ (x y : L) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ B x y) :
    (Subgroup.center E).map C.proj =
      ((((TensorProduct.mk ℤ ℚ L 1).range ⊓
        (2 : ℤ) • (B.baseChange ℚ).dualSubmodule (TensorProduct.mk ℤ ℚ L 1).range).comap
        (TensorProduct.mk ℤ ℚ L 1)).map
          ((2 : ℤ) • (⊤ : Submodule ℤ L)).mkQ).toAddSubgroup.toSubgroup := by
  rw [map_center_eq_modTwoBilinForm_ker B C hcomm, ← modTwoBilinForm_ker_eq]
  rfl

/-- A surjective sign evaluation with kernel twice the lattice identifies the
actual compact Cartan with the quotient of the lattice by twice the lattice.
Under that identification the reduced radical is the image of the centre. -/
theorem exists_sign_equiv_map_radical_eq_center {G : Type*} [CommGroup G]
    (D : RealCoveringGroup.AlgebraicDoubleCover G E)
    (q : Multiplicative L →* G) (hq : Function.Surjective q)
    (hker : ∀ x : L, q (Multiplicative.ofAdd x) = 1 ↔
      x ∈ (2 : ℤ) • (⊤ : Submodule ℤ L))
    (hcomm : ∀ (x y : L) (a b : E),
      D.proj a = q (Multiplicative.ofAdd x) → D.proj b = q (Multiplicative.ofAdd y) →
      ⁅a, b⁆ = D.z ^ B x y) :
    ∃ e : Multiplicative (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) ≃* G,
      (∀ x : L, e (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
        q (Multiplicative.ofAdd x)) ∧
      (modTwoBilinForm B).ker.toAddSubgroup.toSubgroup.map e.toMonoidHom =
        (Subgroup.center E).map D.proj := by
  let Q : Submodule ℤ L := (2 : ℤ) • (⊤ : Submodule ℤ L)
  let qa : L →ₗ[ℤ] Additive G := q.toAdditiveRight.toIntLinearMap
  have hqa : Q ≤ qa.ker := by
    intro x hx
    exact (hker x).mpr hx
  let f : Multiplicative (L ⧸ Q) →* G :=
    (Q.liftQ qa hqa).toAddMonoidHom.toMultiplicativeLeft
  have hf (x : L) : f (Multiplicative.ofAdd (Submodule.Quotient.mk x)) =
      q (Multiplicative.ofAdd x) := rfl
  have hfi : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    ext p
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective Q p.toAdd
    have hp : Multiplicative.ofAdd (Submodule.Quotient.mk x) = p :=
      congrArg Multiplicative.ofAdd hx
    rw [← hp, MonoidHom.mem_ker, Subgroup.mem_bot, hf]
    change q (Multiplicative.ofAdd x) = 1 ↔ (Submodule.Quotient.mk x : L ⧸ Q) = 0
    exact (hker x).trans (Submodule.Quotient.mk_eq_zero (p := Q) (x := x)).symm
  have hfs : Function.Surjective f := by
    intro g
    obtain ⟨x, rfl⟩ := hq g
    exact ⟨Multiplicative.ofAdd (Submodule.Quotient.mk x.toAdd), hf x.toAdd⟩
  let e := MulEquiv.ofBijective f ⟨hfi, hfs⟩
  let Dq : RealCoveringGroup.AlgebraicDoubleCover (Multiplicative (L ⧸ Q)) E :=
    { D with
      proj := e.symm.toMonoidHom.comp D.proj
      surjective := e.symm.surjective.comp D.surjective
      kernel_iff := fun a ↦ by
        change e.symm (D.proj a) = 1 ↔ a = 1 ∨ a = D.z
        rw [← e.symm.map_one, e.symm.injective.eq_iff]
        exact D.kernel_iff a }
  have hp : e.toMonoidHom.comp Dq.proj = D.proj := by
    ext a
    exact e.apply_symm_apply (D.proj a)
  have hc := map_center_eq_modTwoBilinForm_ker B Dq (fun x y a b ha hb ↦ by
    apply hcomm x y a b
    · exact (e.apply_symm_apply (D.proj a)).symm.trans
        ((congrArg e ha).trans (hf x))
    · exact (e.apply_symm_apply (D.proj b)).symm.trans
        ((congrArg e hb).trans (hf y)))
  refine ⟨e, hf, ?_⟩
  rw [← hc, Subgroup.map_map, hp]

end Langlands.RealCoveringGroups
