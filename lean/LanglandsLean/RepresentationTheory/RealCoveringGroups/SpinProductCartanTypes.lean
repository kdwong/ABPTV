import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-! # Genuine Cartan types on the fibre product of two spin covers -/

noncomputable section

open RealCoveringGroup Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

private theorem centralInvolution_eq_one_or_neg_one {H V : Type*} [Group H]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) [IsIrreducible ρ]
    (z : Subgroup.center H) (hz : (z.val : H) * z.val = 1) :
    ρ z.val = 1 ∨ ρ z.val = -1 := by
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (ρ z.val - 1)
      apply_mem_toSubmodule g v hv := by
        have he : ρ z.val v = v := sub_eq_zero.mp hv
        have hcomm : ρ z.val (ρ g v) = ρ g (ρ z.val v) := by
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
            (z.property).comm g]
        exact sub_eq_zero.mpr (hcomm.trans (congrArg (ρ g) he)) }
  rcases eq_bot_or_eq_top W with h | h
  · right
    apply LinearMap.ext
    intro v
    have hs : ρ z.val (ρ z.val v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, hz, map_one, Module.End.one_apply]
    have hw : ρ z.val v + v ∈ W := sub_eq_zero.mpr (by
      rw [map_add, hs, Module.End.one_apply, add_comm])
    have hv : ρ z.val v + v = 0 := by
      change ρ z.val v + v ∈ (⊥ : Submodule ℂ V)
      exact show ρ z.val v + v ∈ (⊥ : Subrepresentation ρ) from h ▸ hw
    exact eq_neg_of_add_eq_zero_left hv
  · left
    apply LinearMap.ext
    intro v
    have hv : v ∈ W := h.symm ▸ (show v ∈ (⊤ : Subrepresentation ρ) from trivial)
    exact sub_eq_zero.mp hv

open DoubleCoverDifference

variable {M L R : Type*} [Group M] [Group L] [Group R]
  (CL : AlgebraicDoubleCover M L) (CR : AlgebraicDoubleCover M R)

local notation "P" => fiberProduct CL CR
local notation "d" => diagonalInvolution CL CR
local notation "l" => leftInvolution CL CR
local notation "r" => rightInvolution CL CR

/-- The left projection of the fibre product. -/
def spinCartanFst : P →* L := (MonoidHom.fst L R).comp (P).subtype

/-- The right projection of the fibre product. -/
def spinCartanSnd : P →* R := (MonoidHom.snd L R).comp (P).subtype

theorem spinCartanSnd_surjective : Function.Surjective (spinCartanSnd CL CR) := by
  intro y
  obtain ⟨x, hx⟩ := CL.surjective (CR.proj y)
  exact ⟨⟨(x, y), hx⟩, rfl⟩

theorem spinCartanFst_surjective : Function.Surjective (spinCartanFst CL CR) := by
  intro x
  obtain ⟨y, hy⟩ := CR.surjective (CL.proj x)
  exact ⟨⟨(x, y), hy.symm⟩, rfl⟩

private theorem spinCartanSnd_ker (x : P) : spinCartanSnd CL CR x = 1 ↔ x = 1 ∨ x = l := by
  constructor
  · intro h
    change x.val.2 = 1 at h
    have hproj : CL.proj x.val.1 = CR.proj x.val.2 :=
      (mem_fiberProduct CL CR x.val).mp x.property
    have he : CL.proj x.val.1 = 1 := by rw [hproj, h, map_one]
    rcases (CL.kernel_iff _).mp he with hx | hx
    · exact Or.inl (Subtype.ext (Prod.ext hx h))
    · exact Or.inr (Subtype.ext (Prod.ext hx h))
  · rintro (rfl | rfl) <;> rfl

private theorem spinCartanLeft_mem_center : l ∈ Subgroup.center P :=
  Subgroup.mem_center_iff.mpr fun x ↦ Subtype.ext
    (Prod.ext (CL.z_central x.val.1).symm (by
      change x.val.2 * 1 = 1 * x.val.2
      rw [mul_one, one_mul]))

private def spinCartanFiber_swap :
    P ≃* fiberProduct CR CL where
  toFun x := ⟨(x.val.2, x.val.1),
    (mem_fiberProduct CR CL _).mpr ((mem_fiberProduct CL CR _).mp x.property).symm⟩
  invFun x := ⟨(x.val.2, x.val.1),
    (mem_fiberProduct CL CR _).mpr ((mem_fiberProduct CR CL _).mp x.property).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
private theorem spinCartan_descend_snd (ρ : Representation ℂ P V) [IsIrreducible ρ]
    (hg : ρ d = -1) (hl : ρ l = 1) :
    ∃ α : Representation ℂ R V, IsIrreducible α ∧ α CR.z = -1 ∧
      α.comp (spinCartanSnd CL CR) = ρ := by
  let p := spinCartanSnd CL CR
  let : IsTrivial (ρ.comp p.ker.subtype) := ⟨fun x ↦ by
    change ρ x.val = 1
    rcases (spinCartanSnd_ker CL CR x.val).mp x.property with hx | hx
    · rw [hx, map_one]
    · rw [hx, hl]⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective p (spinCartanSnd_surjective CL CR)
  let α := (ρ.ofQuotient p.ker).comp e.symm.toMonoidHom
  have heq : α.comp p = ρ := by
    apply DFunLike.ext
    intro g
    change ρ.ofQuotient p.ker (e.symm (p g)) = ρ g
    rw [show e.symm (p g) = QuotientGroup.mk g from e.symm_apply_apply (QuotientGroup.mk g)]
    rfl
  have hi : IsIrreducible α :=
    (irreducible_comp_surjective_iff p (spinCartanSnd_surjective CL CR) α).mp
      (heq.symm ▸ inferInstance)
  refine ⟨α, hi, ?_, heq⟩
  change (α.comp p) d = -1
  rw [heq, hg]

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible Cartan representation on which the diagonal
scalar acts by minus one factors through exactly one spin Cartan,
where its scalar again acts by minus one. -/
theorem spinCartan_genuine_irreducible_factor (ρ : Representation ℂ P V)
    (hi : IsIrreducible ρ) (hg : ρ d = -1) :
    ((∃ α : Representation ℂ L V, IsIrreducible α ∧ α CL.z = -1 ∧
      α.comp (spinCartanFst CL CR) = ρ) ∧ ρ r = 1) ∨
    ((∃ α : Representation ℂ R V, IsIrreducible α ∧ α CR.z = -1 ∧
      α.comp (spinCartanSnd CL CR) = ρ) ∧ ρ l = 1) := by
  letI := hi
  have hL : (l : P) * l = 1 := Subtype.ext (Prod.ext CL.z_mul_z (one_mul (1 : R)))
  rcases centralInvolution_eq_one_or_neg_one ρ
    ⟨l, spinCartanLeft_mem_center CL CR⟩ hL with H | H
  · exact Or.inr ⟨spinCartan_descend_snd CL CR ρ hg H, H⟩
  · have hR : ρ r = 1 := by
      have he : ρ l * ρ r = ρ d := by rw [← map_mul, left_mul_right]
      rw [H, hg, neg_mul, one_mul] at he
      exact neg_injective he
    let e := spinCartanFiber_swap CL CR
    let τ := ρ.comp e.symm.toMonoidHom
    letI : IsIrreducible τ := (irreducible_comp_surjective_iff _ e.symm.surjective ρ).mpr hi
    have htD : τ (diagonalInvolution CR CL) = -1 := hg
    have htL : τ (leftInvolution CR CL) = 1 := hR
    obtain ⟨α, hα, hz, he⟩ := spinCartan_descend_snd CR CL τ htD htL
    refine Or.inl ⟨⟨α, hα, hz, ?_⟩, hR⟩
    apply DFunLike.ext
    intro g
    have h := DFunLike.congr_fun he (e g)
    change α (spinCartanFst CL CR g) = ρ (e.symm (e g)) at h
    rw [e.symm_apply_apply] at h
    exact h

end Langlands.RealCoveringGroups
