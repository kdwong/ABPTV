import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions

/-! # Algebraic induction from the compact Levi subgroup -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.CompactInduction

variable {H K E V : Type*} [Group H] [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V]
  (G : ComplexAffineGroup K) (i : H →* K) (τ : Representation ℂ H E)

/-- Regular compact sections inside the representation by right translation.

Blueprint: harish_chandra.compact_induction
-/
def space : Subrepresentation (coind i τ) where
  toSubmodule := (regularFunctions G E).comap (coindV i τ).subtype
  apply_mem_toSubmodule k f hf :=
    regularFunctions.right (G := G) (f := f.val) hf k

set_option quotPrecheck false
local notation "C" => (space G i τ).toSubmodule
local notation "R₀" => (space G i τ).toRepresentation

-- Deliberately unmarked. This is the inherited additive group of the submodule.
@[instance_reducible] def additive : AddCommGroup C := Submodule.addCommGroup (R := ℂ) C
attribute [local instance] additive

/-- Right translation on regular compact sections is rational.

Blueprint: harish_chandra.compact_induction
-/
theorem rational : G.IsRational R₀ := by
  apply regularFunctions.rational ((coindV i τ).subtype.comp (C).subtype)
    ((coindV i τ).subtype_injective.comp (C).subtype_injective)
  intro f
  exact regularFunctions.translate (G := G) (f := f.val.val) f.property

/-- Evaluation at the identity is equivariant for the compact Levi group.

Blueprint: harish_chandra.compact_induction
-/
def evaluation : IntertwiningMap ((R₀).comp i) τ where
  toLinearMap := (LinearMap.proj 1).comp ((coindV i τ).subtype.comp (C).subtype)
  isIntertwining' h := LinearMap.ext fun v ↦ by
    change v.val.val (1 * i h) = τ h (v.val.val 1)
    rw [one_mul, ← v.val.property h 1, mul_one]

/-- Evaluation after right translation recovers the compact section.

Blueprint: harish_chandra.compact_induction
-/
theorem translate (k : K) (v : C) :
    evaluation G i τ (R₀ k v) = v.val.val k := congrArg v.val.val (one_mul k)

/-- The evaluations at the compact group determine a section.

Blueprint: harish_chandra.compact_induction
-/
theorem ext {v w : C} (h : ∀ k, evaluation G i τ (R₀ k v) = evaluation G i τ (R₀ k w)) :
    v = w := by
  simp only [translate] at h
  exact Subtype.ext (Subtype.ext (funext h))

/-- A compact section with zero evaluations is zero.

Blueprint: harish_chandra.compact_induction
-/
theorem separates (v : C) (h : ∀ k, evaluation G i τ (R₀ k v) = 0) : v = 0 :=
  ext G i τ fun k ↦ (h k).trans (by rw [map_zero, map_zero])

/-- Every compact section occurs with its prescribed values.

Blueprint: harish_chandra.compact_induction
-/
theorem exists_section (f : K → E) (hf : Parabolic.IsCompactSection G i τ f) :
    ∃ v : C, ∀ k, evaluation G i τ (R₀ k v) = f k := by
  let v : C := ⟨⟨f, hf.equivariant⟩, (show f ∈ regularFunctions G E from ⟨hf.finite, hf.regular⟩)⟩
  exact ⟨v, fun k ↦ translate G i τ k v⟩

variable {ρ : Representation ℂ K V} (h : G.IsRational ρ)
  (b : IntertwiningMap (ρ.comp i) τ)

private def sectionOf (h : G.IsRational ρ) (v : V) : C :=
  ⟨⟨fun k ↦ b (ρ k v), fun x k ↦ by
    change b (ρ (i x * k) v) = τ x (b (ρ k v))
    rw [map_mul, Module.End.mul_apply]
    exact b.isIntertwining _ _ x (ρ k v)⟩, by
    change (fun k ↦ b (ρ k v)) ∈ regularFunctions G E
    obtain ⟨S, hv, hS⟩ := h.1 v
    refine ⟨⟨LinearMap.range (b.toLinearMap.comp S.toSubmodule.subtype),
      inferInstance, fun k ↦ ⟨⟨ρ k v, S.apply_mem_toSubmodule k hv⟩, rfl⟩⟩,
      fun l ↦ h.2 v (l.comp b.toLinearMap)⟩⟩

/-- The compact Frobenius lift of an equivariant map.

Blueprint: harish_chandra.compact_induction
-/
def lift (h : G.IsRational ρ) (b : IntertwiningMap (ρ.comp i) τ) :
    ρ.IntertwiningMap R₀ where
  toLinearMap := {
    toFun := sectionOf G i τ b h
    map_add' v w := Subtype.ext (Subtype.ext (funext fun k ↦ by
      change b (ρ k (v+w)) = b (ρ k v) + b (ρ k w)
      rw [map_add, map_add]))
    map_smul' c v := Subtype.ext (Subtype.ext (funext fun k ↦ by
      change b (ρ k (c • v)) = c • b (ρ k v)
      rw [map_smul, map_smul])) }
  isIntertwining' k := LinearMap.ext fun v ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
    change b (ρ x (ρ k v)) = b (ρ (x*k) v)
    rw [map_mul, Module.End.mul_apply]))

/-- Evaluation recovers the original compact Levi map.

Blueprint: harish_chandra.compact_induction
-/
theorem evaluation_lift (v : V) : evaluation G i τ (lift G i τ h b v) = b v := by
  change b (ρ 1 v) = b v
  rw [map_one, Module.End.one_apply]

/-- The compact lift is uniquely determined by its evaluation.

Blueprint: harish_chandra.compact_induction
-/
theorem lift_unique (a : ρ.IntertwiningMap R₀) (ha : ∀ v, evaluation G i τ (a v) = b v) :
    a = lift G i τ h b := by
  refine DFunLike.ext _ _ fun v ↦ ext G i τ fun k ↦ ?_
  rw [← a.isIntertwining, ← (lift G i τ h b).isIntertwining, ha, evaluation_lift]

end Langlands.HarishChandra.CompactInduction
