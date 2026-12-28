import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInduction
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential

/-! # Bilinear compact Frobenius reciprocity -/

noncomputable section

open Langlands.RealCoveringGroups Representation
open scoped TensorProduct

namespace Langlands.HarishChandra

variable {K U V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {π : Representation ℂ K U} {ρ : Representation ℂ K V}

/-- Tensor products of rational compact representations are rational,
with no finiteness restriction on either representation.

Blueprint: harish_chandra.compact_bilinear
-/
theorem rational_tensor (h : G.IsRational π) (h' : G.IsRational ρ) :
    G.IsRational (π.tprod ρ) := by
  apply regularFunctions.rational (LinearMap.id (R := ℂ) (M := U ⊗[ℂ] V)) Function.injective_id
  intro t
  change (fun k ↦ (π.tprod ρ) k t) ∈ regularFunctions G _
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact (regularFunctions G (U ⊗[ℂ] V)).zero_mem
  | add x y hx hy =>
    simp only [map_add]
    exact (regularFunctions G (U ⊗[ℂ] V)).add_mem hx hy
  | tmul u v =>
    obtain ⟨S, hu, hS⟩ := h.1 u
    obtain ⟨T, hv, hT⟩ := h'.1 v
    let j := TensorProduct.map S.toSubmodule.subtype T.toSubmodule.subtype
    refine ⟨⟨j.range, Module.Finite.range j, fun k ↦ ?_⟩, fun l ↦ ?_⟩
    · exact ⟨(⟨_, S.apply_mem_toSubmodule k hu⟩ : S.toSubmodule) ⊗ₜ[ℂ]
        (⟨_, T.apply_mem_toSubmodule k hv⟩ : T.toSubmodule), by
          simp only [j, TensorProduct.map_tmul, Submodule.subtype_apply, Representation.tprod_apply]⟩
    obtain ⟨a, ha, _⟩ := ComplexAffineGroup.bilinear_differential h
      (compactDifferential_spec h 0) (compactDifferential_spec h' 0) (TensorProduct.curry l) u v
    exact ⟨a, fun k ↦ by rw [ha]; rfl⟩

namespace CompactInduction

attribute [local instance] additive

variable {H E : Type*} [Group H] [AddCommGroup E] [Module ℂ E]
  (i : H →* K) (τ : Representation ℂ H E)

set_option quotPrecheck false
local notation "C" => (space G i τ).toSubmodule
local notation "R₀" => (space G i τ).toRepresentation

/-- A bilinear equivariant map lifts to regular sections.

Blueprint: harish_chandra.compact_bilinear
-/
theorem lift_bilinear (h : G.IsRational π) (h' : G.IsRational ρ) (B : U →ₗ[ℂ] V →ₗ[ℂ] E)
    (hc : ∀ k u v, B (π (i k) u) (ρ (i k) v) = τ k (B u v)) :
    ∃ L : U →ₗ[ℂ] V →ₗ[ℂ] C, (∀ u v, evaluation G i τ (L u v) = B u v) ∧
      ∀ k u v, R₀ k (L u v) = L (π k u) (ρ k v) := by
  let b : IntertwiningMap ((π.tprod ρ).comp i) τ :=
    ⟨TensorProduct.lift B, fun k ↦ TensorProduct.ext' fun u v ↦ hc k u v⟩
  let T := lift G i τ (rational_tensor h h') b
  exact ⟨TensorProduct.curry T.toLinearMap,
    fun u v ↦ evaluation_lift G i τ (rational_tensor h h') b (u ⊗ₜ[ℂ] v),
    fun k u v ↦ (T.isIntertwining _ _ k (u ⊗ₜ[ℂ] v)).symm⟩

end CompactInduction

end Langlands.HarishChandra
