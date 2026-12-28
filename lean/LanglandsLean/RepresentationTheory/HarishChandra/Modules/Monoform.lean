import Mathlib.RepresentationTheory.Irreducible

/-! # Monoform modules and the graph criterion -/

noncomputable section

open Representation

namespace Langlands.HarishChandra

variable {Γ D E k : Type*} [Field k] [Monoid Γ] [AddCommGroup D] [Module k D]
  [AddCommGroup E] [Module k E] {π : Representation k Γ D} {τ : Representation k Γ E}

/-- Every nonzero morphism from a submodule is injective.

Blueprint: harish_chandra.monoform
-/
def IsMonoform (π : Representation k Γ D) : Prop :=
  Nontrivial D ∧ ∀ S : Subrepresentation π, ∀ f : S.toRepresentation.IntertwiningMap π,
    f ≠ 0 → Function.Injective f

set_option maxHeartbeats 650000 in
/-- Express monoformness using linear relations stable under the diagonal action.

Blueprint: harish_chandra.monoform
-/
theorem monoform_iff_graph :
    IsMonoform π ↔ Nontrivial D ∧ ∀ R : Submodule k (D × D),
      (∀ d x y, (x,y) ∈ R → (π d x,π d y) ∈ R) →
      (∀ y, (0,y) ∈ R → y = 0) → ∀ v : D, v ≠ 0 → (v,0) ∈ R →
      ∀ x y, (x,y) ∈ R → y = 0 := by
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h R hr hi v hv hv' x y hxy
    let S : Subrepresentation π :=
      ⟨R.map (LinearMap.fst k D D), fun d w hw ↦ by
        obtain ⟨⟨s,t⟩,hst,rfl⟩ := hw
        exact ⟨_,hr d s t hst,rfl⟩⟩
    have hex (s : S.toSubmodule) : ∃ t, (s.val,t) ∈ R := by
      obtain ⟨⟨w,t⟩,hwt,he⟩ := s.property
      exact ⟨t, (show w = s.val from he) ▸ hwt⟩
    choose f hf using hex
    have hu (s : S.toSubmodule) (t : D) (ht : (s.val,t) ∈ R) : f s = t := by
      apply sub_eq_zero.mp
      apply hi
      simpa only [Prod.mk_sub_mk, sub_self] using R.sub_mem (hf s) ht
    let a : S.toRepresentation.IntertwiningMap π :=
      ⟨{ toFun := f
         map_add' := fun w z ↦ hu _ _ (R.add_mem (hf w) (hf z))
         map_smul' := fun c w ↦ hu _ _ (R.smul_mem c (hf w)) },
        fun d ↦ LinearMap.ext fun w ↦ hu _ _ (hr d _ _ (hf w))⟩
    let w : S.toSubmodule := ⟨v,_,hv',rfl⟩
    have ha : a = 0 := by
      by_contra hn
      exact hv (congrArg Subtype.val (h S a hn
        (show a w = a 0 from (hu w 0 hv').trans (map_zero a).symm)))
    let z : S.toSubmodule := ⟨x,_,hxy,rfl⟩
    exact (hu z y hxy).symm.trans (DFunLike.congr_fun ha z)
  intro h S f hn
  apply (injective_iff_map_eq_zero f).mpr
  intro v hv
  by_contra he
  let R := LinearMap.range (S.toSubmodule.subtype.prod f.toLinearMap)
  have hr (d x y) (hxy : (x,y) ∈ R) : (π d x,π d y) ∈ R := by
    obtain ⟨w,hw⟩ := hxy
    change (w.val, f w) = (x,y) at hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
    exact ⟨S.toRepresentation d w,Prod.ext rfl (f.isIntertwining _ _ d w)⟩
  have hi (y) (hy : (0,y) ∈ R) : y = 0 := by
    obtain ⟨w,hw⟩ := hy
    change (w.val,f w) = (0,y) at hw
    obtain ⟨hw',rfl⟩ := Prod.mk.inj hw
    rw [show w = 0 from Subtype.ext hw', map_zero]
  apply hn
  refine DFunLike.ext _ _ fun w ↦ h R hr hi v.val (fun e ↦ he (Subtype.ext e)) ?_ w.val (f w)
    ⟨w,rfl⟩
  exact ⟨v,Prod.ext rfl hv⟩

/-- Isomorphic modules are monoform simultaneously.

Blueprint: harish_chandra.monoform
-/
theorem IsMonoform.of_equiv (h : IsMonoform π) (e : Representation.Equiv τ π) :
    IsMonoform τ := by
  obtain ⟨hd,h⟩ := monoform_iff_graph.mp h
  rw [monoform_iff_graph]
  refine ⟨e.symm.injective.nontrivial,fun R hr hi v hv hv' x y hxy ↦ ?_⟩
  let T := R.comap (e.symm.toLinearMap.prodMap e.symm.toLinearMap)
  have he (d x) : e.symm (π d x) = τ d (e.symm x) :=
    e.symm.toIntertwiningMap.isIntertwining _ _ d x
  have ht (d x y) (hx : (x,y) ∈ T) : (π d x,π d y) ∈ T := by
    change (e.symm (π d x), e.symm (π d y)) ∈ R
    rw [he, he]
    exact hr d _ _ hx
  have hu (y) (hy : (0,y) ∈ T) : y = 0 := by
    change (e.symm 0, e.symm y) ∈ R at hy
    rw [map_zero] at hy
    exact e.symm.injective ((hi _ hy).trans (map_zero _).symm)
  refine e.injective ((h T ht hu (e v) (fun he ↦ hv (e.injective
    (he.trans (map_zero _).symm))) ?_ (e x) (e y) ?_).trans (map_zero _).symm)
  · change (e.symm (e v),e.symm 0) ∈ R
    rwa [e.symm_apply_apply, map_zero]
  change (e.symm (e x), e.symm (e y)) ∈ R
  rwa [e.symm_apply_apply,e.symm_apply_apply]

end Langlands.HarishChandra
