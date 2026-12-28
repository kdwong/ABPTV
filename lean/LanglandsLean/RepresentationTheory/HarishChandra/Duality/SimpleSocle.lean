import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakIntegral
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Finite double contragredients and simple submodules -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "X" => (joint ρ σ)
local notation "Y" => (joint (dual ρ) (dualLie h))

include h ha

/-- Every finite functional on the contragredient of an admissible
module is evaluation at a unique vector.

Blueprint: harish_chandra.simple_socle
-/
theorem finite_double_dual (z : (finitePart (dual ρ).dual).toSubmodule) :
    ∃! v : V, ∀ f : F, z.val f = f.val v := by
  let q : ρ.IntertwiningMap (dual ρ).dual :=
    ⟨(F).subtype.flip, fun k ↦ LinearMap.ext fun v ↦ LinearMap.ext fun f ↦ by
      change f.val (ρ k v) = f.val (ρ (k⁻¹)⁻¹ v)
      rw [inv_inv]⟩
  let p : (dual (dual ρ)).IntertwiningMap (dual ρ).dual :=
    ⟨(finitePart (dual ρ).dual).toSubmodule.subtype, fun _ ↦ rfl⟩
  have hz (f : F) (hf : ∀ x, q x f = 0) (u : (finitePart (dual ρ).dual).toSubmodule) :
      p u f = 0 := by
    have he : f = 0 := Subtype.ext (LinearMap.ext hf)
    rw [he, map_zero]
  obtain ⟨x, hx⟩ := weakly_represented P.reductive h.1 ha (rational_dual (rational_dual h.1))
    (locallyFinite_part _) q p hz z
  refine ⟨x, fun f ↦ (LinearMap.congr_fun hx f).symm, fun y hy ↦ ?_⟩
  by_contra hne
  obtain ⟨f, hf, _⟩ := exists_dual_annihilator h ⊥
    (show y - x ∉ (⊥ : Subrepresentation X) from sub_ne_zero.mpr hne)
  apply hf
  rw [map_sub, ← hy, sub_eq_zero]
  exact (LinearMap.congr_fun hx f).symm

set_option maxHeartbeats 900000 in
/-- If the finite dual has a greatest proper submodule then any simple
submodule is contained in every nonzero submodule.

Blueprint: harish_chandra.simple_socle
-/
theorem least_of_dual_greatest (N : Subrepresentation Y)
    (hn : IsGreatest {D : Subrepresentation Y | D ≠ ⊤} N)
    (S : Subrepresentation X) [S.toRepresentation.IsIrreducible] :
    IsLeast {T : Subrepresentation X | T ≠ ⊥} S := by
  have hu : ∃ f : F, f ∉ N := by
    by_contra! he
    exact hn.1 (top_unique fun f _ ↦ he f)
  obtain ⟨f, hf⟩ := hu
  obtain ⟨z, hz, hN⟩ := exists_dual_annihilator (contragredient h) N hf
  obtain ⟨v, hv, _⟩ := finite_double_dual h ha z
  have hv0 : v ≠ 0 := by
    intro he
    exact hz (by rw [hv, he, map_zero])
  have hm (T : Subrepresentation X) (ht : T ≠ ⊥) : v ∈ T := by
    let A : Subrepresentation Y :=
      { toSubmodule := ((F) ⊓ T.toSubmodule.dualAnnihilator).comap (F).subtype
        apply_mem_toSubmodule w u hu :=
          ⟨(Y w u).property, (Submodule.mem_dualAnnihilator _).mpr
            (dual_annihilator_stable h T u ((Submodule.mem_dualAnnihilator _).mp hu.2) w)⟩ }
    have hA : A ≠ ⊤ := by
      intro he
      apply ht
      refine bot_unique fun x hx ↦ ?_
      by_contra hne
      obtain ⟨u, hu, _⟩ := exists_dual_annihilator h ⊥ hne
      have hu' : u ∈ A := he.symm ▸ Submodule.mem_top
      exact hu ((Submodule.mem_dualAnnihilator _).mp hu'.2 x hx)
    by_contra hn'
    obtain ⟨u, hu, hu'⟩ := exists_dual_annihilator h T hn'
    have hmem : u ∈ A := ⟨u.property, (Submodule.mem_dualAnnihilator _).mpr hu'⟩
    exact hu ((hv u).symm.trans (hN u (hn.2 (show A ≠ ⊤ from hA) hmem)))
  have hs : S ≠ ⊥ := by
    intro he
    apply (bot_ne_top : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤)
    refine top_unique fun x _ ↦ ?_
    exact (show x = 0 from Subtype.ext (show x.val ∈ (⊥ : Subrepresentation X) from he ▸ x.property))
  refine ⟨hs, fun T ht ↦ ?_⟩
  let U : Subrepresentation S.toRepresentation :=
    ⟨T.toSubmodule.comap S.toSubmodule.subtype, fun w _ hu ↦ T.apply_mem_toSubmodule w hu⟩
  rcases eq_bot_or_eq_top U with h0 | h1
  · have hmem : (⟨v, hm S hs⟩ : S.toSubmodule) ∈ U := hm T ht
    rw [h0] at hmem
    exact (hv0 (congrArg Subtype.val (show (⟨v, hm S hs⟩ : S.toSubmodule) = 0 from hmem))).elim
  exact fun x hx ↦ (show (⟨x, hx⟩ : S.toSubmodule) ∈ U from h1.symm ▸ Submodule.mem_top)

end Langlands.HarishChandra
