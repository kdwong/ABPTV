import LanglandsLean.RepresentationTheory.HarishChandra.Families.ScalarSamples
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularForms
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.GenericOpposite

/-! # The equations of eigenforms at the evaluation slope -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g) (η : Module.Dual ℂ g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ η} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  (hp : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)) (hk : ∀ Z, η (P.embedding Z) = 0)

variable {D : Set ℂ} {f : D → Module.Dual ℂ V} {U U' S : Submodule ℂ V} {b : Set g}

include h

include hν in
set_option maxHeartbeats 500000 in
/-- Rescale an affine eigenvalue equation at the reciprocal parameter.

Blueprint: harish_chandra.sample_equations
-/
theorem IsCompactFamily.sample_equation (hD : 0 ∉ D) (Y : g) (v : V) (c : ℂ)
    (he : ∀ z, f z (σ z.val Y v) = (c + z.val * η Y) • f z v) :
    sampleValues f (affineSymbol η σ Y v) +
      sampleParameter D (sampleValues f ((σ 0 Y - c • 1) v)) = 0 := by
  funext z
  have hz : z.val ≠ 0 := fun h₀ ↦ hD (h₀ ▸ z.property)
  change f z ((σ 1 Y - σ 0 Y) v - η Y • v) +
    z.val⁻¹ • f z (σ 0 Y v - c • v) = 0
  have heq := he z
  rw [h.affine_line hν,map_add,map_smul,add_smul,mul_smul] at heq
  rw [map_sub,map_sub,map_smul,map_smul]
  apply smul_right_injective ℂ hz
  dsimp only
  rw [smul_add,smul_inv_smul₀ hz,smul_zero,smul_sub]
  rw [show z.val • f z ((σ 1 Y - σ 0 Y) v) =
    (c • f z v + z.val • η Y • f z v) - f z (σ 0 Y v) from eq_sub_of_add_eq ((add_comm _ _).trans heq)]
  abel

include hk in
/-- The centered symbol depends only on the class modulo the compact algebra.

Blueprint: harish_chandra.sample_equations
-/
theorem IsCompactFamily.symbol_mod_compact (Y : g) (Z : P.group.Lie) :
    affineSymbol η σ (Y + P.embedding Z) = affineSymbol η σ Y := by
  have hd : σ 1 (P.embedding Z) = σ 0 (P.embedding Z) :=
    P.group.differential_unique ((h.compatible 1).2.2 Z) ((h.compatible 0).2.2 Z)
  simp only [affineSymbol,map_add,hd,add_sub_add_right_eq_sub,hk,add_zero]

include hp hν in
/-- A genuine equation in the radical reduces divisibility to the Levi component.

Blueprint: harish_chandra.sample_equations
-/
theorem IsCompactFamily.sample_levi (hD : 0 ∉ D) (Y : p) (v : V)
    (he : ∀ z, f z (σ z.val (A.j Y - e.b (A.r Y)) v) = 0)
    (hL : sampleValues f (affineSymbol η σ (e.b (A.r Y)) v) ∈
      (LinearMap.range (sampleValues f)).map (sampleParameter D)) :
    sampleValues f (affineSymbol η σ (A.j Y) v) ∈
      (LinearMap.range (sampleValues f)).map (sampleParameter D) := by
  have hz : η (A.j Y - e.b (A.r Y)) = 0 := by
    rw [map_sub,← A.jt,hp,hp,A.rt,sub_self]
  have h₁ := h.sample_equation (η := η) (f := f) hν hD (A.j Y - e.b (A.r Y)) v 0
    (fun z ↦ by rw [he,hz,mul_zero,add_zero,zero_smul])
  obtain ⟨L,hl⟩ := affineSymbol_linear η σ
  rw [← hl,map_sub,LinearMap.sub_apply,hl,hl,map_sub] at h₁
  have hm : sampleValues f (affineSymbol η σ (A.j Y) v) -
      sampleValues f (affineSymbol η σ (e.b (A.r Y)) v) ∈
      (LinearMap.range (sampleValues f)).map (sampleParameter D) := by
    rw [eq_neg_of_add_eq_zero_left h₁]
    exact Submodule.neg_mem _ (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _))
  have hh := ((LinearMap.range (sampleValues f)).map (sampleParameter D)).add_mem hm hL
  rwa [sub_add_cancel] at hh

end Langlands.HarishChandra.Parabolic
