import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SubmoduleTestForm
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FinitePower
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.EigenformDepth

/-! # Detection by a fixed finite truncation -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  {b c : ℝ} (hI : Osborne.IsIwasawa P i a H B)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Module.Finite ℂ u] [LieModule.IsNilpotent u u]

include hI in
set_option maxHeartbeats 1400000 in
/-- One fixed truncation detects every nonzero pair submodule of the
given admissible module. No finite generation of that module is required.

Blueprint: harish_chandra.detect_submodules
-/
theorem HasBoundedExponents.detect (hb : HasBoundedExponents ρ σ i H b c)
    (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
    {d : ℕ} (hd : c < b + d) (C : Subrepresentation (joint ρ σ))
    (hc : C.toSubmodule ≤ power (σ '' (B : Set g)) d) : C = ⊥ := by
  have := P.finite
  by_contra hn
  obtain ⟨U,f,η,hu,⟨v,hv,hfv⟩,hf,hη⟩ := submodule_test_form hI h ha C hn
  have ht := (hb U f η ⟨v,hv,hfv⟩ hf hη).2
  obtain ⟨T,hT,w,hw,he⟩ := finite_power h ha B (hc (hu hv))
  let M := GK.submodule (X := ofActions h) T
  let j : Hom M.compact M.differential ρ σ :=
    mkHom T.toSubmodule.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hm := hb.submodule j T.toSubmodule.subtype_injective
  obtain ⟨p,_,hp,hp'⟩ := hm.annihilator hI hT
  obtain ⟨S,hS,hW⟩ := hI.weights M.differential
  let L := U.toSubmodule.comap T.toSubmodule.subtype
  have hs (Z : g) : L ≤ L.comap (M.differential Z) :=
    fun _ hx ↦ U.apply_mem_toSubmodule (FreeMonoid.of (.inr Z)) hx
  have hl : ∀ z : ℂ, z.re < b → p.eval z ≠ 0 := fun z h₀ h₁ ↦ h₀.not_ge (hp' z h₁).1
  have he' : η.re < b + d * (1 : ℝ) := by rw [mul_one]; exact ht.trans_lt hd
  have hh := eigenform_depth (M.differential.comp i) (hI.good hT).finite
    (hI.action_span M.differential) hW hS one_pos hp hl L (fun _ hx ↦ hs _ hx)
    (fun Y ↦ hs (i Y)) (f.comp T.toSubmodule.subtype)
    (fun Y _ hx ↦ hf Y _ hx) (fun _ hx ↦ hη _ hx) he'
  apply hfv
  rw [← he]
  exact hh w (show T.toSubmodule.subtype w ∈ U by rw [he]; exact hv) hw

end Langlands.HarishChandra.Jacquet
