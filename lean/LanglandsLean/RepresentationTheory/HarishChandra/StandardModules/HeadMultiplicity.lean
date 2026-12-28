import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CompactLift
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage

/-! # Multiplicity one of the simple quotient -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  {η : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option quotPrecheck false
local notation "X" => joint ρ σ
local notation "Y" => joint η δ
local notation "F" => (finitePart ρ.dual).toSubmodule

include h

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- If a nonzero coefficient of the head is distinguished by a leading
value vanishing on the kernel, the head occurs in no proper submodule.

Blueprint: harish_chandra.head_multiplicity
-/
theorem head_multiplicity
    (T : IntertwiningMap X Y) (hk : IsGreatest {C : Subrepresentation X | C ≠ ⊤} (T.ker _ _))
    (L : V → F → ℂ)
    (he : ∀ v w (f g : F), (∀ d, f.val (X d v) = g.val (X d w)) → L v f = L w g)
    (hz : ∀ w g, T w = 0 → L w g = 0)
    (hn : ∃ v, ∃ f : F, (∀ u, T u = 0 → f.val u = 0) ∧ L v f ≠ 0)
    (C : Subrepresentation X) (hC : C ≠ ⊤)
    (b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation) : b = 0 := by
  have := irreducible_range T hk
  rcases IsIrreducible.surjective_or_eq_zero b with hb | hb
  · obtain ⟨v, f, hf, hnf⟩ := hn
    let S : Subrepresentation ρ :=
      ⟨C.toSubmodule, fun k ↦ C.apply_mem_toSubmodule (FreeMonoid.of (.inl k))⟩
    let J := T.range _ _
    let B : Subrepresentation η :=
      ⟨J.toSubmodule, fun k ↦ J.apply_mem_toSubmodule (FreeMonoid.of (.inl k))⟩
    let τ := B.toRepresentation
    let q : ρ.IntertwiningMap τ :=
      ⟨T.toLinearMap.rangeRestrict, fun k ↦ LinearMap.ext fun x ↦
        Subtype.ext (T.isIntertwining _ _ (FreeMonoid.of (.inl k)) x)⟩
    let u : S.toRepresentation.IntertwiningMap τ :=
      ⟨b.toLinearMap, fun k ↦ b.isIntertwining' (FreeMonoid.of (.inl k))⟩
    have hs := h.1.semisimple P.reductive
    obtain ⟨r, hr⟩ := equivariant_retraction hs S
    obtain ⟨A, hA⟩ := exists_intertwining_lift_of_semisimple hs q
      T.toLinearMap.surjective_rangeRestrict (u.comp r)
    obtain ⟨g, hg⟩ := finite_pullback A f
    obtain ⟨w, hw⟩ := hb (q v)
    apply False.elim
    apply hnf
    refine (he v w.val f g fun d ↦ ?_).trans (hz _ _ (hk.2 hC w.property))
    have hw' : T (A (X d w.val)) = T (X d v) := by
      let y := C.toRepresentation d w
      have hq : q (A y.val) = u (r y.val) := hA _
      rw [hr y] at hq
      change q (A y.val) = b (C.toRepresentation d w) at hq
      rw [b.isIntertwining, hw] at hq
      exact (congrArg Subtype.val hq).trans (T.isIntertwining _ _ d v).symm
    rw [hg]
    exact (sub_eq_zero.mp ((map_sub f.val _ _).symm.trans
      (hf _ (by rw [map_sub, hw', sub_self]))))
  exact hb

end Langlands.HarishChandra
