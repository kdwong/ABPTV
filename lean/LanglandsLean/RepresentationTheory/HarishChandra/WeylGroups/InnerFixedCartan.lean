import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanEigenvalue

/-! # Conjugating a real element of the centre of a Cartan centralizer -/

noncomputable section

open LieAlgebra LieModule Module RootPairing
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {s : Type u} [LieRing s] [LieAlgebra ℂ s] [Module.Finite ℂ s] [IsKilling ℂ s]
  (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1700000 in
/-- The stabilizer preserves the real centre of a Cartan centralizer.

Blueprint: harish_chandra.inner_fixed_cartan
-/
theorem transport_fixed_cartan {H Y : t} (a : s ≃ₗ[ℂ] s)
    (hl : ∀ X W, a ⁅X,W⁆ = ⁅a X,a W⁆) (he : a H = H)
    (hr : ∀ i : t.root, ∃ r : ℝ, i.val Y = (r : ℂ))
    (hv : ∀ i : t.root, i.val H = 0 → i.val Y = 0) :
    ∃ Z : t, a Y = Z ∧ (∀ i : t.root, ∃ r : ℝ, i.val Z = (r : ℂ)) ∧
      ∀ i : t.root, i.val H = 0 → i.val Z = 0 := by
  have hc (W : s) (hw : ⁅(H : s),W⁆ = 0) : ⁅a Y,W⁆ = 0 := by
    obtain ⟨X,rfl⟩ := a.surjective W
    have hx : ⁅(H : s),X⁆ = 0 := a.injective (by rw [hl,he,hw,map_zero])
    rw [← hl,root_centralizer_mono H Y hv X hx,map_zero]
  have hn : a Y ∈ t.normalizer := by
    refine (t.mem_normalizer_iff _).mpr fun W hw ↦ ?_
    have hh : ⁅(H : s),W⁆ = 0 := congrArg Subtype.val (trivial_lie_zero t t H ⟨W,hw⟩)
    rw [hc W hh]
    exact t.zero_mem
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
  let Z : t := ⟨a Y,hn⟩
  refine ⟨Z,rfl,fun i ↦ ?_,fun i hi ↦ ?_⟩
  · obtain ⟨W,hW,hw⟩ := i.val.exists_ne_zero
    obtain ⟨X,rfl⟩ := a.surjective W
    have hx : X ≠ 0 := fun h ↦ hw (by rw [h,map_zero])
    have h : ⁅(Y : s),X⁆ = i.val Z • X := by
      apply a.injective
      rw [hl,map_smul]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hW Z
    exact real_cartan_eigenvalue (LieHom.id : s →ₗ⁅ℂ⁆ s)
      (fun W ↦ ⟨W,by intro U; change ⁅W-W,U⁆ = 0; rw [sub_self,zero_lie]⟩) Y hr hx h
  · obtain ⟨W,hW,hw⟩ := i.val.exists_ne_zero
    have hh : ⁅(H : s),W⁆ = 0 :=
      (IsKilling.lie_eq_smul_of_mem_rootSpace hW H).trans (by rw [hi,zero_smul])
    have h : i.val Z • W = 0 :=
      (IsKilling.lie_eq_smul_of_mem_rootSpace hW Z).symm.trans (hc W hh)
    exact (smul_eq_zero.mp h).resolve_right hw

end Langlands.HarishChandra.Jacquet
