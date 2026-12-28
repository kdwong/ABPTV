import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Serre
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient

/-! # Finite generation of a standard module and its simple image -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}
  (h : IsGKModule P ρ σ)

include h

/-- The finite compact span of any vector outside the greatest proper
submodule generates the whole module over the enveloping algebra.

Blueprint: harish_chandra.standard_finiteness
-/
theorem finite_generation_of_greatest (N : Subrepresentation (joint ρ σ))
    (hn : IsGreatest {S : Subrepresentation (joint ρ σ) | S ≠ ⊤} N) :
    IsFinitelyGeneratedLieAction σ := by
  have hv : ∃ v, v ∉ N := by
    by_contra! hh
    exact hn.1 (top_unique fun v _ ↦ hh v)
  obtain ⟨v, hv⟩ := hv
  obtain ⟨S, hs, hS⟩ := h.1.1 v
  let R := UniversalEnvelopingAlgebra ℂ g
  let a := lift ℂ σ
  let : Module R V := Module.compHom V a.toRingHom
  let : IsScalarTower ℂ R V := ⟨fun c u w ↦ by
    change a (c • u) w = c • a u w
    rw [map_smul, LinearMap.smul_apply]⟩
  let L := Submodule.span R (S.toSubmodule : Set V)
  let B := L.restrictScalars ℂ
  have hK (k : K) : B ≤ B.comap (ρ k) := by
    intro w hw
    change ρ k w ∈ L
    change w ∈ Submodule.span R (S.toSubmodule : Set V) at hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span (S.apply_mem_toSubmodule k hw)
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul u x _ hx =>
      change ρ k (lift ℂ σ u x) ∈ L
      rw [enveloping_covariance h]
      exact L.smul_mem (adjointU P k u) hx
  have hg (Y : g) : B ≤ B.comap (σ Y) := by
    intro w hw
    change σ Y w ∈ L
    rw [← envelopingAction_ι_apply]
    exact L.smul_mem (ι ℂ Y) hw
  have ht : stable B hK hg = ⊤ := by
    by_contra hne
    exact hv (hn.2 (show stable B hK hg ≠ ⊤ from hne)
      (show v ∈ L from Submodule.subset_span hs))
  have hL : L = ⊤ := top_unique fun w _ ↦
    (show w ∈ stable B hK hg from ht.symm ▸ Submodule.mem_top)
  have hfg : L.FG := (Module.Finite.iff_fg.mp hS).span
  exact (Module.finite_def.mpr (hL ▸ hfg : (⊤ : Submodule R V).FG) : Module.Finite R V)

/-- With admissibility this is a Harish-Chandra module in the project's sense.

Blueprint: harish_chandra.standard_finiteness
-/
theorem harish_chandra_of_greatest (ha : P.group.FiniteMultiplicities ρ)
    (N : Subrepresentation (joint ρ σ))
    (hn : IsGreatest {S : Subrepresentation (joint ρ σ) | S ≠ ⊤} N) :
    IsHarishChandraModule P ρ σ :=
  ⟨h, ha, finite_generation_of_greatest h N hn⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The simple image with the inherited actions lies in the Harish-Chandra
subcategory, even if the target is given only as an algebraic pair module.

Blueprint: harish_chandra.standard_finiteness
-/
theorem harish_chandra_range (ha : P.group.FiniteMultiplicities ρ)
    (Y : GK P) (T : (joint ρ σ).IntertwiningMap Y.obj.ρ)
    (hk : IsGreatest {S : Subrepresentation (joint ρ σ) | S ≠ ⊤} (T.ker _ _)) :
    harishChandra P (GK.submodule (X := Y) (T.range _ _)) := by
  let Z := GK.submodule (X := Y) (T.range _ _)
  let q : ρ.IntertwiningMap Z.compact := ⟨T.toLinearMap.rangeRestrict,
    fun k ↦ LinearMap.ext fun x ↦ Subtype.ext (T.isIntertwining _ _ (FreeMonoid.of (.inl k)) x)⟩
  have hz : P.group.FiniteMultiplicities Z.compact :=
    ha.of_surjective (h.1.semisimple P.reductive) q T.toLinearMap.surjective_rangeRestrict
  have hi : (joint Z.compact Z.differential).IsIrreducible := by
    rw [GK.joint_eq]
    exact irreducible_range T hk
  refine ⟨Z.compact, Z.differential, harish_chandra_of_greatest Z.compatible hz ⊥ ?_,
    (GK.joint_eq _).symm⟩
  exact ⟨bot_ne_top, fun S hs ↦ (eq_bot_or_eq_top S).resolve_right hs |>.le⟩

end Langlands.HarishChandra
