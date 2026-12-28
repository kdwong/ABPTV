import LanglandsLean.RepresentationTheory.HarishChandra.Duality.SimpleSocle
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient

/-! # Simplicity of the finite contragredient -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ) [(joint ρ σ).IsIrreducible]

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "X" => (joint ρ σ)
local notation "Y" => (joint (dual ρ) (dualLie h))

include h

/-- The contragredient of a simple module is nonzero.

Blueprint: harish_chandra.dual_simplicity
-/
theorem dual_nontrivial : Nontrivial F := by
  have hv : ∃ v, v ∉ (⊥ : Subrepresentation X) := by
    by_contra! ha
    exact (bot_ne_top : (⊥ : Subrepresentation X) ≠ ⊤) (top_unique fun v _ ↦ ha v)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨f,hf,_⟩ := exists_dual_annihilator h ⊥ hv
  exact ⟨⟨f, 0, fun he ↦ hf (by rw [he]; rfl)⟩⟩

set_option maxHeartbeats 750000 in
/-- For an admissible simple module, the finite bidual rules out
every proper nonzero submodule of its contragredient.

Blueprint: harish_chandra.dual_simplicity
-/
theorem dual_irreducible (ha : P.group.FiniteMultiplicities ρ) :
    (Y).IsIrreducible := by
  have := dual_nontrivial h
  have : Nontrivial (Subrepresentation Y) := by
    obtain ⟨f,hf⟩ := exists_ne (0 : F)
    exact ⟨⟨⊥, ⊤, fun he ↦ hf (show f ∈ (⊥ : Subrepresentation Y) from
      he.symm ▸ Submodule.mem_top)⟩⟩
  constructor
  intro S
  by_cases hS : S = ⊤
  · exact Or.inr hS
  left
  have hu : ∃ f, f ∉ S := by
    by_contra! he
    exact hS (top_unique fun f _ ↦ he f)
  obtain ⟨f,hf⟩ := hu
  obtain ⟨z,hz,hS'⟩ := exists_dual_annihilator (contragredient h) S hf
  obtain ⟨v,hv,_⟩ := finite_double_dual h ha z
  let A : Submodule ℂ V := ⨅ a : S.toSubmodule, LinearMap.ker a.val.val
  have mem (x : V) : x ∈ A ↔ ∀ u ∈ S, u.val x = 0 := by
    simp only [A, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
    rfl
  have hK (k : K) : A ≤ A.comap (ρ k) := by
    intro x hx
    refine (mem _).mpr fun u hu ↦ ?_
    have h₀ := (mem _).mp hx _ (S.apply_mem_toSubmodule (FreeMonoid.of (.inl k⁻¹)) hu)
    change u.val (ρ (k⁻¹)⁻¹ x) = 0 at h₀
    rwa [inv_inv] at h₀
  have hg (Z : g) : A ≤ A.comap (σ Z) := by
    intro x hx
    refine (mem _).mpr fun u hu ↦ ?_
    exact neg_eq_zero.mp ((mem _).mp hx _
      (S.apply_mem_toSubmodule (FreeMonoid.of (.inr Z)) hu))
  have ht : stable A hK hg = ⊤ := by
    refine (eq_bot_or_eq_top _).resolve_left fun he ↦ ?_
    have hm : v ∈ stable A hK hg :=
      (mem _).mpr fun u hu ↦ (hv u).symm.trans (hS' u hu)
    rw [he] at hm
    exact hz (by rw [hv, show v = 0 from hm, map_zero])
  refine bot_unique fun u hu ↦ ?_
  change u = 0
  exact Subtype.ext (LinearMap.ext fun x ↦ (mem x).mp
    (show x ∈ stable A hK hg from ht.symm ▸ Submodule.mem_top) u hu)

end Langlands.HarishChandra
