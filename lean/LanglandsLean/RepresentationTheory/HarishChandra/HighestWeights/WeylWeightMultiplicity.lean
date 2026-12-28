import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.NilpotentConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.WeylWeightSet

/-!
# Weyl invariance of weight multiplicities

Finite exponential conjugation by the operators of a simple-root
triple intertwines the original and reflected Cartan actions.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A rank-one triple with nilpotent root operators implements the Cartan reflection by a linear equivalence.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_linearEquiv_reflecting_cartan_action
    (h : LieSubalgebra ℂ g) (H : h) (E F : g) (t : IsSl2Triple (H : g) E F)
    (α : Module.Dual ℂ h) (hα : α H = 2)
    (hE : ∀ Y : h, ⁅(Y : g), E⁆ = α Y • E)
    (hF : ∀ Y : h, ⁅(Y : g), F⁆ = (-α Y) • F)
    (hEN : IsNilpotent (toEnd ℂ g V E)) (hFN : IsNilpotent (toEnd ℂ g V F)) :
    ∃ q : V ≃ₗ[ℂ] V, ∀ (Y : h) (v : V),
      ⁅(Y : g), q v⁆ = q (⁅(Y : g), v⁆ - α Y • ⁅(H : g), v⁆) := by
  let A := Module.End ℂ V
  let : Algebra ℚ (Module.End ℂ V) := Algebra.compHom _ (algebraMap ℚ ℂ)
  let d := toEnd ℂ g V
  have hHE : d (H : g) * d E - d E * d (H : g) = (2 : ℚ) • d E := by
    change ⁅d (H : g), d E⁆ = _
    rw [← d.map_lie, t.lie_h_e_smul ℂ, map_smul, Algebra.compHom_smul_def]
    norm_num
  have hHF : d (H : g) * d F - d F * d (H : g) = (-2 : ℚ) • d F := by
    change ⁅d (H : g), d F⁆ = _
    rw [← d.map_lie, t.lie_lie_smul_f ℂ, map_neg, map_smul, Algebra.compHom_smul_def]
    norm_num
  have hEF : d E * d F - d F * d E = d (H : g) := by
    change ⁅d E, d F⁆ = _
    rw [← d.map_lie, t.lie_e_f]
  obtain ⟨q, hqH, hqfix⟩ := exists_unit_conjugating_rankOne
    (d E) (d F) (d (H : g)) hEN hFN hHE hHF hEF
  let C : A →ₗ[ℂ] A :=
    (LinearMap.mulRight ℂ (↑q⁻¹ : A)).comp (LinearMap.mulLeft ℂ (q : A))
  have hConj (Y : h) : C (d (Y : g)) = d (Y : g) - α Y • d (H : g) := by
    let Y₀ := Y - (α Y / 2) • H
    have hY₀ : α Y₀ = 0 := by
      change α (Y - (α Y / 2) • H) = 0
      rw [map_sub, map_smul, hα, smul_eq_mul]
      ring
    have hcommE : Commute (d E) (d (Y₀ : g)) := by
      apply Commute.symm
      apply sub_eq_zero.mp
      change ⁅d (Y₀ : g), d E⁆ = 0
      rw [← d.map_lie, hE, hY₀, zero_smul, map_zero]
    have hcommF : Commute (d F) (d (Y₀ : g)) := by
      apply Commute.symm
      apply sub_eq_zero.mp
      change ⁅d (Y₀ : g), d F⁆ = 0
      rw [← d.map_lie, hF, hY₀, neg_zero, zero_smul, map_zero]
    have hq₀ : C (d (Y₀ : g)) = d (Y₀ : g) := hqfix _ hcommE hcommF
    have hq₁ : C (d (H : g)) = -d (H : g) := hqH
    have hd₀ : d (Y₀ : g) = d (Y : g) - (α Y / 2) • d (H : g) := by
      change d ((Y : g) - (α Y / 2) • (H : g)) = _
      rw [map_sub, map_smul]
    rw [hd₀, map_sub, map_smul, hq₁] at hq₀
    rw [sub_eq_iff_eq_add.mp hq₀]
    module
  have hInter (Y : h) :
      d (Y : g) * (q : A) = (q : A) * (d (Y : g) - α Y • d (H : g)) := by
    have he : C (d (Y : g) - α Y • d (H : g)) = d (Y : g) := by
      rw [map_sub, map_smul, hConj, show C (d (H : g)) = -d (H : g) from hqH]
      module
    change (q : A) * (d (Y : g) - α Y • d (H : g)) * (↑q⁻¹ : A) = d (Y : g) at he
    have he' := congrArg (fun a : A ↦ a * (q : A)) he
    simpa only [mul_assoc, Units.inv_mul, mul_one] using he'.symm
  let Q : V ≃ₗ[ℂ] V :=
    { toLinearMap := (q : A)
      invFun := (↑q⁻¹ : A)
      left_inv := fun v ↦ by
        change ((↑q⁻¹ : A) * (q : A)) v = v
        rw [Units.inv_mul, Module.End.one_apply]
      right_inv := fun v ↦ by
        change ((q : A) * (↑q⁻¹ : A)) v = v
        rw [Units.mul_inv, Module.End.one_apply] }
  refine ⟨Q, fun Y v ↦ ?_⟩
  change d (Y : g) ((q : A) v) = (q : A) (d (Y : g) v - α Y • d (H : g) v)
  have he := DFunLike.congr_fun (hInter Y) v
  simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    toEnd_apply_apply] using he

set_option backward.isDefEq.respectTransparency false in
private theorem finrank_weightSpace_le_of_reflected_cartan_action
    [Module.Finite ℂ V] (h : LieSubalgebra ℂ g) (H : h) (α ξ : Module.Dual ℂ h)
    (q : V ≃ₗ[ℂ] V) (hq : ∀ (Y : h) (v : V),
      ⁅(Y : g), q v⁆ = q (⁅(Y : g), v⁆ - α Y • ⁅(H : g), v⁆)) :
    Module.finrank ℂ (weightSpace V (ξ : h → ℂ)) ≤
      Module.finrank ℂ (weightSpace V ((ξ - ξ H • α : Module.Dual ℂ h) : h → ℂ)) := by
  let W := (weightSpace V (ξ : h → ℂ)).toSubmodule
  let W' := (weightSpace V ((ξ - ξ H • α : Module.Dual ℂ h) : h → ℂ)).toSubmodule
  have hmem (v : W) : q (v : V) ∈ W' := by
    change q (v : V) ∈ weightSpace V ((ξ - ξ H • α : Module.Dual ℂ h) : h → ℂ)
    rw [mem_weightSpace]
    have hv := (mem_weightSpace (ξ : h → ℂ) (v : V)).mp v.property
    intro Y
    change ⁅(Y : g), q (v : V)⁆ = (ξ Y - ξ H * α Y) • q (v : V)
    rw [hq, show ⁅(Y : g), (v : V)⁆ = ξ Y • (v : V) from hv Y,
      show ⁅(H : g), (v : V)⁆ = ξ H • (v : V) from hv H,
      smul_smul, mul_comm (α Y), ← sub_smul, map_smul]
  let f : W →ₗ[ℂ] W' := ((q : V →ₗ[ℂ] V).comp W.subtype).codRestrict W' hmem
  exact LinearMap.finrank_le_finrank_of_injective
    (f := f) (fun v w he ↦ Subtype.ext (q.injective (congrArg Subtype.val he)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The dimensions of Cartan weight spaces in a finite-dimensional module are Weyl invariant.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem finrank_weightSpace_weyl_invariant
    [Module.Finite ℂ g] [IsKilling ℂ g] [Module.Finite ℂ V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem h).Base)
    (w : (IsKilling.rootSystem h).weylGroup)
    (ξ : Module.Dual ℂ h) :
    Module.finrank ℂ (weightSpace V (ξ : h → ℂ)) = Module.finrank ℂ
      (weightSpace V ((RootPairing.Equiv.weightHom (IsKilling.rootSystem h) w.1 ξ :
        Module.Dual ℂ h) : h → ℂ)) := by
  let P := IsKilling.rootSystem h
  let m (η : Module.Dual ℂ h) := Module.finrank ℂ (weightSpace V (η : h → ℂ))
  have hs (i : b.support) (η : Module.Dual ℂ h) :
      m η = m (RootPairing.Equiv.weightHom P (RootPairing.weylGroup.ofIdx P i.1).1 η) := by
    let a : h.root := i.1
    let α : Module.Dual ℂ h := a.1
    let H := IsKilling.coroot a.1
    have ha := h.isNonZero_coe_root a
    have hα : α H = 2 := IsKilling.root_apply_coroot ha
    obtain ⟨Y, E, F, t, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
    have he : Y = (H : g) := t.h_eq_coroot ha hE hF
    have ht : IsSl2Triple (H : g) E F := he ▸ t
    have hEa (T : h) : ⁅(T : g), E⁆ = α T • E := IsKilling.lie_eq_smul_of_mem_rootSpace hE T
    have hFa (T : h) : ⁅(T : g), F⁆ = (-α T) • F := IsKilling.lie_eq_smul_of_mem_rootSpace hF T
    obtain ⟨q, hq⟩ := exists_linearEquiv_reflecting_cartan_action (V := V)
      h H E F ht α hα hEa hFa (LieModule.isNilpotent_toEnd_of_mem_rootSpace (K := ℂ) (L := g) (M := V) h ha hE)
      (LieModule.isNilpotent_toEnd_of_mem_rootSpace (K := ℂ) (L := g) (M := V) h (neg_ne_zero.mpr ha) hF)
    change m η = m ((RootPairing.Equiv.reflection P a).weightEquiv P P η)
    rw [RootPairing.Equiv.reflection_weightEquiv, P.reflection_apply]
    have h₁ : m η ≤ m (η - η H • α) :=
      finrank_weightSpace_le_of_reflected_cartan_action h H α η q hq
    have h₂ : m (η - η H • α) ≤ m ((η - η H • α) - (η - η H • α) H • α) :=
      finrank_weightSpace_le_of_reflected_cartan_action h H α (η - η H • α) q hq
    have hrev : (η - η H • α) - (η - η H • α) H • α = η := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hα, smul_eq_mul]
      module
    rw [hrev] at h₂
    exact le_antisymm h₁ h₂
  change m ξ = m (RootPairing.Equiv.weightHom P w.1 ξ)
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [TauCeti.wordProd_cons]
    change m ξ = m (RootPairing.Equiv.weightHom P
      ((RootPairing.weylGroup.ofIdx P i.1).1 * (TauCeti.wordProd P b l).1) ξ)
    rw [map_mul]
    exact ih.trans (hs i _)

end Langlands.RealCoveringGroups
