import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity

/-! # Simple joint quotients determined by a multiplicity space -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g U V S T : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
  {μ : Representation ℂ K U} {ρ : Representation ℂ K V} {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {π : Representation ℂ K S} {l : g →ₗ⁅ℂ⁆ Module.End ℂ S}
  {τ : Representation ℂ K T} {r : g →ₗ⁅ℂ⁆ Module.End ℂ T}
  [IsSimpleModule (jointActionAlgebra τ r) T]
  (hρ : Representation.IsSemisimpleRepresentation ρ) (i : μ.IntertwiningMap ρ)
  (p : Hom ρ d π l) (q : Hom ρ d τ r)
  (hp : Function.Surjective p) (hq : Function.Surjective q)
  (hi : ∃ u, p (i u) ≠ 0) (hj : ∃ u, q (i u) ≠ 0)
  (h : ∀ f : μ.IntertwiningMap ρ, ∃ a : ℂ,
    (∀ u, p (f u) = a • p (i u)) ∧ ∀ u, q (f u) = a • q (i u))

include hρ hp hi hj h in
private theorem ker_le : LinearMap.ker p.toLinearMap ≤ LinearMap.ker q.toLinearMap := by
  let D := (LinearMap.ker p.toLinearMap).map q.toLinearMap
  have hs (a : FreeMonoid (K ⊕ g)) (t : T) (ht : t ∈ D) : joint τ r a t ∈ D := by
    obtain ⟨x, hx, rfl⟩ := ht
    refine ⟨joint ρ d a x, LinearMap.mem_ker.mpr ?_, q.isIntertwining _ _ a x⟩
    exact (p.isIntertwining _ _ a x).trans
      ((congrArg (joint π l a) (LinearMap.mem_ker.mp hx)).trans (map_zero _))
  have : Nontrivial T := IsSimpleModule.nontrivial (jointActionAlgebra τ r) T
  rcases (isSimpleModule_jointActionModule_iff τ r).mp inferInstance D
      (fun k ↦ hs (FreeMonoid.of (.inl k))) (fun X ↦ hs (FreeMonoid.of (.inr X))) with e | e
  · intro x hx
    have hw : q x ∈ D := ⟨x, hx, rfl⟩
    rw [e, Submodule.mem_bot] at hw
    exact LinearMap.mem_ker.mpr hw
  have he : Function.Surjective ((Hom.group p).prod (Hom.group q)) := by
    rintro ⟨s, t⟩
    obtain ⟨x, rfl⟩ := hp s
    obtain ⟨y, hy, ey⟩ := (show t - q x ∈ D from e.symm ▸ Submodule.mem_top)
    refine ⟨x + y, Prod.ext ?_ ?_⟩
    · exact (map_add p x y).trans ((congrArg (p x + ·) (LinearMap.mem_ker.mp hy)).trans (add_zero _))
    · exact (map_add q x y).trans ((congrArg (q x + ·) ey).trans (add_sub_cancel _ _))
  obtain ⟨f, hf⟩ := exists_intertwining_lift_of_semisimple hρ _ he
    (((Hom.group p).comp i).prod 0)
  obtain ⟨a, ha, hb⟩ := h f
  obtain ⟨u, hu⟩ := hj
  have hz : a = 0 := (smul_eq_zero.mp ((hb u).symm.trans (congrArg Prod.snd (hf u)))).resolve_right hu
  obtain ⟨v, hv⟩ := hi
  exact (hv ((show p (i v) = p (f v) from (congrArg Prod.fst (hf v)).symm).trans
    ((ha v).trans (by rw [hz, zero_smul])))).elim

variable [IsSimpleModule (jointActionAlgebra π l) S]

include hρ hp hq hi hj h in
/-- If the images of each group intertwiner in two simple quotients
are the same scalar multiples of a fixed surviving intertwiner, then
the quotients are jointly equivalent.

Blueprint: harish_chandra.simple_quotients
-/
theorem equiv_of_multiplicity :
    ∃ e : S ≃ₗ[ℂ] T, (∀ k s, e (π k s) = τ k (e s)) ∧ ∀ X s, e (l X s) = r X (e s) := by
  have hk := le_antisymm (ker_le hρ i p q hp hi hj h) (ker_le hρ i q p hq hj hi
    fun f ↦ (h f).imp fun _ hx ↦ hx.symm)
  let e := (p.toLinearMap.quotKerEquivOfSurjective hp).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (q.toLinearMap.quotKerEquivOfSurjective hq))
  have he (v : V) : e (p v) = q v := by
    change e (p.toLinearMap v) = q.toLinearMap v
    unfold e
    rw [LinearEquiv.trans_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, LinearEquiv.trans_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have heq (a : FreeMonoid (K ⊕ g)) (s : S) : e (joint π l a s) = joint τ r a (e s) := by
    obtain ⟨v, rfl⟩ := hp s
    rw [← p.isIntertwining, he, he, q.isIntertwining]
  exact ⟨e, fun k ↦ heq (FreeMonoid.of (.inl k)), fun X ↦ heq (FreeMonoid.of (.inr X))⟩

end Langlands.HarishChandra

