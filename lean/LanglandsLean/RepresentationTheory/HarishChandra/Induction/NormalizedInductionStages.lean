import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries

/-! # Twisting by a normalizing character -/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Twisting a representation by a character multiplies the action of each
group element by the value of the character at that element.

Blueprint: harish_chandra.induced_actions, unitary_shimura.normalized_induction_stages
-/
def scalarCharacterTwist {Q : Type*} [Group Q] (χ : Q →* ℂˣ) (σ : Representation ℂ Q V) :
    Representation ℂ Q V where
  toFun q := (χ q : ℂ) • σ q
  map_one' := by simp
  map_mul' p q := by rw [χ.map_mul, Units.val_mul, σ.map_mul, smul_mul_smul_comm]

theorem scalarCharacterTwist_irreducible {K : Type*} [Group K] (χ : K →* ℂˣ) (ρ : Representation ℂ K V)
    (hρ : IsIrreducible ρ) : IsIrreducible (scalarCharacterTwist χ ρ) := by
  let := hρ
  let e : Subrepresentation (scalarCharacterTwist χ ρ) ≃o Subrepresentation ρ := {
    toFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦ by
      have h := S.toSubmodule.smul_mem (↑((χ k)⁻¹) : ℂ) (S.apply_mem_toSubmodule k hv)
      change (↑((χ k)⁻¹) : ℂ) • ((χ k : ℂ) • ρ k v) ∈ S.toSubmodule at h
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h⟩
    invFun := fun S ↦ ⟨S.toSubmodule, fun k v hv ↦
      S.toSubmodule.smul_mem (χ k : ℂ) (S.apply_mem_toSubmodule k hv)⟩
    left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
    map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

end Langlands.RealCoveringGroups
