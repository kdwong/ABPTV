import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Irreducibility when an element exchanges two connected summands -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Two inequivalent irreducible summands exchanged by an ambient element
give an irreducible representation of the ambient group.

Blueprint: unitary_shimura.orthogonal_reflected_irreducibility
-/
theorem isIrreducible_of_inequivalent_exchanged_summands
    {H G V : Type*} [Group H] [Group G] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (φ : H →* G) (ρ : Representation ℂ G V)
    (S T : Subrepresentation (ρ.comp φ))
    [IsIrreducible S.toRepresentation] [IsIrreducible T.toRepresentation]
    (hST : IsCompl S.toSubmodule T.toSubmodule)
    (hne : ¬ Nonempty (S.toRepresentation.Equiv T.toRepresentation)) (g : G)
    (hswap : S.toSubmodule.map (ρ g) = T.toSubmodule)
    (hswap' : T.toSubmodule.map (ρ g) = S.toSubmodule) : IsIrreducible ρ := by
  let τ : Representation ℂ H V := ρ.comp φ
  let E := S.toSubmodule.prodEquivOfIsCompl T.toSubmodule hST
  have hE (h : H) (v : V) : E.symm (τ h v) =
      (S.toRepresentation h (E.symm v).1, T.toRepresentation h (E.symm v).2) := by
    apply E.injective
    rw [E.apply_symm_apply]
    change τ h v = τ h (E.symm v).1.val + τ h (E.symm v).2.val
    rw [← map_add]
    exact congrArg (τ h) (E.apply_symm_apply v).symm
  let p : τ.IntertwiningMap S.toRepresentation :=
    ⟨(LinearMap.fst ℂ S.toSubmodule T.toSubmodule).comp E.symm.toLinearMap,
      fun h ↦ LinearMap.ext fun v ↦ congrArg Prod.fst (hE h v)⟩
  let q : τ.IntertwiningMap T.toRepresentation :=
    ⟨(LinearMap.snd ℂ S.toSubmodule T.toSubmodule).comp E.symm.toLinearMap,
      fun h ↦ LinearMap.ext fun v ↦ congrArg Prod.snd (hE h v)⟩
  have hsum (v : V) : (p v).val + (q v).val = v := E.apply_symm_apply v
  let : Nontrivial S.toRepresentation.asModule :=
    IsSimpleModule.nontrivial ℂ[H] S.toRepresentation.asModule
  let : Nontrivial S.toSubmodule := S.toRepresentation.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : S.toSubmodule)
  have hbt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have htop : s.val ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
    rw [← h] at htop
    exact hs (Subtype.ext ((Submodule.mem_bot ℂ).mp htop))
  refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := ?_ }
  intro P
  by_cases hP : P = ⊥
  · exact Or.inl hP
  right
  let : Nontrivial P.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h ↦ hP (Subrepresentation.toSubmodule_injective h))
  let : Module.Finite ℂ P.toSubmodule := Module.Finite.of_injective P.toSubmodule.subtype Subtype.val_injective
  obtain ⟨U, hU⟩ := exists_irreducible_subrepresentation_of_finite (P.toRepresentation.comp φ)
  let := hU
  let j : U.toRepresentation.IntertwiningMap τ :=
    ⟨P.toSubmodule.subtype.comp U.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  let pU := p.comp j
  let qU := q.comp j
  have hor : S.toSubmodule ≤ P.toSubmodule ∨ T.toSubmodule ≤ P.toSubmodule := by
    rcases IsIrreducible.bijective_or_eq_zero pU with hp | hp
    · have hq := (IsIrreducible.bijective_or_eq_zero qU).resolve_left
        (fun hq ↦ hne ⟨(pU.ofBijective hp).symm.trans (qU.ofBijective hq)⟩)
      left
      intro y hy
      obtain ⟨w, hw⟩ := hp.2 (⟨y, hy⟩ : S.toSubmodule)
      have hz : qU w = 0 := DFunLike.congr_fun hq w
      have h := hsum (j w)
      change (pU w).val + (qU w).val = j w at h
      rw [hw, hz, Submodule.coe_zero, add_zero] at h
      have he : y = (w.val : V) := h
      exact he.symm ▸ w.val.property
    · rcases IsIrreducible.bijective_or_eq_zero qU with hq | hq
      · right
        intro y hy
        obtain ⟨w, hw⟩ := hq.2 (⟨y, hy⟩ : T.toSubmodule)
        have hz : pU w = 0 := DFunLike.congr_fun hp w
        have h := hsum (j w)
        change (pU w).val + (qU w).val = j w at h
        rw [hw, hz, Submodule.coe_zero, zero_add] at h
        have he : y = (w.val : V) := h
        exact he.symm ▸ w.val.property
      · let : Nontrivial U.toRepresentation.asModule :=
          IsSimpleModule.nontrivial ℂ[H] U.toRepresentation.asModule
        let : Nontrivial U.toSubmodule := U.toRepresentation.asModuleEquiv.symm.toEquiv.nontrivial
        obtain ⟨w, hw⟩ := exists_ne (0 : U.toSubmodule)
        have h := hsum (j w)
        change (pU w).val + (qU w).val = j w at h
        have hz₁ : pU w = 0 := DFunLike.congr_fun hp w
        have hz₂ : qU w = 0 := DFunLike.congr_fun hq w
        rw [hz₁, hz₂, Submodule.coe_zero, zero_add] at h
        exact (hw (hj (h.symm.trans (map_zero j).symm))).elim
  have hSP : S.toSubmodule ≤ P.toSubmodule := hor.elim id (fun h ↦ by
    rw [← hswap']
    exact Submodule.map_le_iff_le_comap.mpr (fun _ hv ↦ P.apply_mem_toSubmodule g (h hv)))
  have hTP : T.toSubmodule ≤ P.toSubmodule := by
    rw [← hswap]
    exact Submodule.map_le_iff_le_comap.mpr (fun _ hv ↦ P.apply_mem_toSubmodule g (hSP hv))
  apply Subrepresentation.toSubmodule_injective
  exact top_unique (hST.sup_eq_top ▸ sup_le hSP hTP)

end Langlands.RealCoveringGroups
