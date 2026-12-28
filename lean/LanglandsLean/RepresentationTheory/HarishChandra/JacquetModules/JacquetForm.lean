import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPairing
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetOpposite

/-! # Leading forms from Casselman duality -/

noncomputable section

open Langlands.RealCoveringGroups Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K g V : Type*} [Group H] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  (h : IsGKModule P ρ σ) (i : H →* K)
  {R : Set g} {a : g} {χ : ℂ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (hR : ∀ Y ∈ R, ∃ c : ℝ, 0 < c ∧ ⁅a,Y⁆ = (c : ℂ) • Y)
  (ha : ∀ n, power (dualLie h '' R) n ≤ (power (dualLie h '' R) n).comap (dualLie h a))
  (hi : ∀ k, P.adjoint (i k) a = a)
  (hr : ∀ k Y, Y ∈ R → P.adjoint (i k) Y ∈ R)
  (q : (finitePart ρ.dual).toSubmodule →ₗ[ℂ] W)
  (hq : ∀ f, q (dualLie h a f) = χ • q f)
  (h₁ : power (dualLie h '' R) 1 ≤ LinearMap.ker q)
  (p : Polynomial ℂ) (hp : ∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0)
  (hk : ∀ f, q f = 0 → aeval (dualLie h a) p f ∈ power (dualLie h '' R) 1)

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "Z" => (weightSpace ha χ)
local notation "X₀" => (joint ρ σ)
local notation "N" => (dualLie h '' R)

include hi hr

private theorem compact_stable (k : H) :
    (∀ f, dual ρ (i k) (dualLie h a f) = dualLie h a (dual ρ (i k) f)) ∧
    ∀ n, power N n ≤ (power N n).comap (dual ρ (i k)) := by
  have h' := (contragredient h).2.1
  refine ⟨fun f ↦ by rw [h', hi], group_stable _ _ ?_⟩
  exact fun Y hY ↦ ⟨_, hr k Y hY, h' _ _⟩

include hR hq h₁ hp hk

set_option maxHeartbeats 800000 in
/-- This eigenspace lies in the compact Levi finite, opposite nilradical
torsion part of the completion.

Blueprint: harish_chandra.jacquet_form
-/
theorem extremal_space (z : Z) :
    (∃ U : Submodule ℂ (completion N), Module.Finite ℂ U ∧
      ∀ k, ∃ y ∈ U, y ∈ Z ∧ Acts (dual ρ (i k)) z.val y) ∧
    ∀ Y (c : ℝ), c < 0 → ⁅a,Y⁆ = (c : ℂ) • Y → Acts (dualLie h Y) z.val 0 := by
  have := P.finite
  obtain ⟨_, hs, hw⟩ := positive_grading (dualLie h) hR
  obtain ⟨b,hb,hb',hn⟩ := normalized_polynomials hw hs hq p hp hk
  have hc := compact_stable h i hi hr
  refine ⟨weight_finite ha hq b hb hb' h₁ (fun k ↦ dual ρ (i k))
    (fun k ↦ (hc k).1) (fun k ↦ (hc k).2) ?_ z, fun Y c hneg he ↦ ?_⟩
  · intro f
    obtain ⟨U,hu,hfin⟩ := (rational_dual h.1).1 f
    exact ⟨U.toSubmodule, hfin, fun k ↦ U.apply_mem_toSubmodule _ hu⟩
  · refine opposite_zero ha hq b hb' hn (neg_pos.mpr hneg) ?_
      (positive_lowering _ hR he) z.property
    have eq := congrArg (dualLie h) he
    rw [LieHom.map_lie, Ring.lie_def, map_smul] at eq
    intro v
    rw [Complex.ofReal_neg, neg_neg]
    exact LinearMap.congr_fun eq v

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Apply the restricted pairing to the canonical projection.
The only exponent hypothesis concerns ordinary coinvariants.

Blueprint: harish_chandra.jacquet_form
-/
theorem leading_form (hne : ∃ f, q f ≠ 0) (B : V →ₗ[ℂ] Module.Dual ℂ Z)
    (hB : IsLeadingPairing h i B) :
    ∃ L : V →ₗ[ℂ] Module.Dual ℂ F,
      (∃ v f, L v f ≠ 0) ∧ (∀ f, q f = 0 → ∀ v, L v f = 0) ∧
      (∀ k v f, L (ρ (i k) v) f = L v (dual ρ (i k)⁻¹ f)) ∧
      (∀ Y, ⁅a,Y⁆ = 0 → (∀ X ∈ R, ⁅Y,X⁆ ∈ R) →
        ∀ v f, L (σ Y v) f = L v (-(dualLie h Y f))) ∧
      (∀ Y (c : ℝ), c < 0 → ⁅a,Y⁆ = (c : ℂ) • Y → ∀ v f, L (σ Y v) f = 0) ∧
      ∀ v w (f g : F), (∀ x, f.val (X₀ x v) = g.val (X₀ x w)) → L v f = L w g := by
  have := P.finite
  obtain ⟨_, hs, hw⟩ := positive_grading (dualLie h) hR
  obtain ⟨u,hu,hu',_⟩ := normalized_polynomials hw hs hq p hp hk
  let b : F →ₗ[ℂ] Z := (project hq u hu hu').codRestrict _ (project_weight ha hq u hu hu')
  let L := (Module.Dual.transpose b).comp B
  have hl (v : V) (f : F) : L v f = B v (b f) := rfl
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, hB.coefficient_eq b u (fun _ _ ↦ rfl)⟩
  · obtain ⟨f,hf⟩ := hne
    by_contra! hz
    have he : project hq u hu hu' f = 0 :=
      congrArg Subtype.val (hB.injective (b f) fun v ↦ hz v f)
    exact hf ((recover hq u hu hu' h₁ f 0 (by rw [he, map_zero, map_zero])).symm.trans
      (map_zero q))
  · intro f hqf v
    have he : b f = 0 := Subtype.ext (project_kernel hq u hu hu' hqf)
    rw [hl, he, map_zero]
  · intro k v f
    refine hB.compact k v (b f) (b (dual ρ (i k)⁻¹ f)) ?_
    have hc := compact_stable h i hi hr k⁻¹
    rw [map_inv] at hc
    exact project_action hq u hu hu' hc.1 hc.2 f
  · intro Y he hy v f
    have he' := congrArg (dualLie h) he
    rw [LieHom.map_lie, Ring.lie_def, map_zero, sub_eq_zero] at he'
    have ht (f : F) : dualLie h Y (dualLie h a f) = dualLie h a (dualLie h Y f) :=
      LinearMap.congr_fun he'.symm f
    exact (hB.infinitesimal Y v (b f) (b (dualLie h Y f))
      (project_action hq u hu hu' ht (lie_stable _ _ hy) f)).trans
        (map_neg (L v) (dualLie h Y f)).symm
  · intro Y c hc he v f
    have h0 := (extremal_space h i hR ha hi hr q hq h₁ p hp hk (b f)).2 Y c hc he
    exact (hB.infinitesimal Y v (b f) (0 : Z) h0).trans (by rw [map_zero, neg_zero])

end Langlands.HarishChandra.Jacquet
