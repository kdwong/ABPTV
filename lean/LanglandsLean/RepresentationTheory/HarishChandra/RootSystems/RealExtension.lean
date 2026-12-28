import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.TranslatedSections

/-! # Extension of a compact section by real parabolic equivariance -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups.Iwasawa

variable {G L R S V : Type*} [Group G] [Group L] [Group R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S]
  (i : L →* G) (j : R →* G) (p : G → L) (k : G → R)
  (h : ∀ g, g = i (p g) * j (k g)) (σ : Representation ℂ L S)
  (ρ : Representation ℂ R V) (q : V →ₗ[ℂ] S)
  (hq : ∀ y r, i y = j r → ∀ v, σ y (q v) = q (ρ r v))

include hq in
private theorem value_eq (v : V) (y : L) (r : R) (a : L) (s : R)
    (he : i y * j r = i a * j s) :
    σ y (q (ρ r v)) = σ a (q (ρ s v)) := by
  have he' : i (a⁻¹ * y) = j (s * r⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he,
      mul_assoc, mul_inv_cancel, mul_one]
  have hb := hq _ _ he' (ρ r v)
  rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, ← Module.End.mul_apply
    (ρ r⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hb
  rw [← hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- Extension of an equivariant compact function to the real group.

Blueprint: unitary_shimura.real_extension
-/
def extend : V →ₗ[ℂ] coindV i σ where
  toFun v := ⟨fun g ↦ σ (p g) (q (ρ (k g) v)), fun y g ↦ by
    rw [← Module.End.mul_apply, ← map_mul]
    apply value_eq i j σ ρ q hq
    rw [← h, map_mul, mul_assoc, ← h g]⟩
  map_add' v w := Subtype.ext (funext fun g ↦ by simp only [map_add]; rfl)
  map_smul' c v := Subtype.ext (funext fun g ↦ by simp only [map_smul]; rfl)

/-- The section can be evaluated in any factorization.

Blueprint: unitary_shimura.real_extension
-/
theorem extend_apply (v : V) (y : L) (r : R) :
    (extend i j p k h σ ρ q hq v).val (i y * j r) = σ y (q (ρ r v)) :=
  value_eq i j σ ρ q hq v _ _ y r (h _).symm

/-- Recovery of the compact function.

Blueprint: unitary_shimura.real_extension
-/
theorem extend_compact (v : V) (r : R) :
    (extend i j p k h σ ρ q hq v).val (j r) = q (ρ r v) := by
  simpa only [map_one, one_mul, Module.End.one_apply] using extend_apply i j p k h σ ρ q hq v 1 r

/-- Parabolic covariance and compact restriction determine the extension.

Blueprint: unitary_shimura.real_extension
-/
theorem extend_unique (Φ : V →ₗ[ℂ] coindV i σ)
    (hΦ : ∀ v r, (Φ v).val (j r) = q (ρ r v)) : Φ = extend i j p k h σ ρ q hq := by
  refine LinearMap.ext fun v ↦ Subtype.ext (funext fun g ↦ ?_)
  rw [h g, (Φ v).property, hΦ, extend_apply]

/-- Right translation by the compact group is the original compact action.

Blueprint: unitary_shimura.real_extension
-/
theorem extend_translate (v : V) (r : R) (g : G) :
    (extend i j p k h σ ρ q hq (ρ r v)).val g =
      (extend i j p k h σ ρ q hq v).val (g * j r) := by
  rw [h g, mul_assoc, ← map_mul, extend_apply, extend_apply, map_mul, Module.End.mul_apply]

end Langlands.RealCoveringGroups.Iwasawa
