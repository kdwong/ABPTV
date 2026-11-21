import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannReflectedSummand
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannRestriction

/-! # Orthogonal Grassmannian extension from a reflection-fixed vector -/

noncomputable section

open Matrix Representation

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "N" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "ιₛ" => ((N).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An injective Grassmannian map on the special orthogonal restriction extends
uniquely when identity evaluation on a reflection-fixed vector determines the map.

Blueprint: unitary_shimura.type_a_even_grassmann_extension
-/
theorem existsUnique_typeAOrthogonalGrassmannIntertwiner_of_fixed_reflection
    (A : Finset J) (b : J) (ρ : Representation ℂ K V)
    (v : V) (hv : ρ (typeAOrthogonalReflection b) v = v) :
    let B := typeAOrthogonalBlockSubgroup A
    let H := B.comap ιₛ
    let P := coind B.subtype (Representation.trivial ℂ B ℂ)
    let Q := coind H.subtype (Representation.trivial ℂ H ℂ)
    (∀ a : IntertwiningMap (ρ.comp ιₛ) Q, (a v).val 1 = 0 → a = 0) →
    ∀ u : IntertwiningMap (ρ.comp ιₛ) Q, Function.Injective u →
      ∃! f : ρ.IntertwiningMap P, Function.Injective f ∧
        ∀ w, typeARestrictOrthogonalGrassmannFunctions A (f w) = u w := by
  intro B H P Q hzero u hu
  let g := typeAOrthogonalReflection b
  let θ := typeASpecialOrthogonalCoordinateConjugation b
  let R := typeARestrictOrthogonalGrassmannFunctions A
  let E := R.ofBijective ⟨typeARestrictOrthogonalGrassmannFunctions_injective A b,
    typeARestrictOrthogonalGrassmannFunctions_surjective A b⟩
  let F := E.symm.toIntertwiningMap.comp u
  have hg : g * g = 1 := typeAOrthogonalReflection_mul_self b
  have hi : g⁻¹ = g := by
    calc
      g⁻¹ = g⁻¹ * (g * g) := by rw [hg, mul_one]
      _ = g := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hθ (s : SO) : ιₛ (θ s) = g * ιₛ s * g := by
    rw [← hi]
    exact typeASpecialOrthogonalCoordinateConjugation_apply b s
  have h₁ (s : SO) : g * ιₛ s = ιₛ (θ s) * g := by
    rw [hθ, mul_assoc (g * ιₛ s), hg, mul_one]
  have h₂ (s : SO) : g * ιₛ (θ s) = ιₛ s * g := by
    rw [hθ, ← mul_assoc g (g * ιₛ s), ← mul_assoc g g, hg, one_mul]
  let F' : IntertwiningMap (ρ.comp ιₛ) (P.comp ιₛ) :=
    ⟨(P g).comp (F.toLinearMap.comp (ρ g)), fun s ↦ LinearMap.ext fun w ↦ by
      change P g (F (ρ g (ρ (ιₛ s) w))) = P (ιₛ s) (P g (F (ρ g w)))
      have hs := F.isIntertwining (ρ.comp ιₛ) (P.comp ιₛ) (θ s) (ρ g w)
      change F (ρ (ιₛ (θ s)) (ρ g w)) = P (ιₛ (θ s)) (F (ρ g w)) at hs
      rw [← Module.End.mul_apply (ρ g), ← map_mul, h₁, map_mul, Module.End.mul_apply, hs,
        ← Module.End.mul_apply (P g), ← map_mul, h₂, map_mul, Module.End.mul_apply]⟩
  let : AddCommGroup (coindV H.subtype (Representation.trivial ℂ H ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := SO → ℂ) _
  have heval : (R (F' v)).val 1 = (R (F v)).val 1 := by
    change (P g (F (ρ g v))).val (ιₛ 1) = (F v).val (ιₛ 1)
    rw [hv, map_one]
    exact typeAOrthogonalGrassmann_evaluation_reflection A b P (IntertwiningMap.id P) (F v)
  have hEq : R.comp F' = R.comp F := sub_eq_zero.mp (hzero (R.comp F' - R.comp F) (by
    change (R (F' v)).val 1 - (R (F v)).val 1 = 0
    exact sub_eq_zero.mpr heval))
  have hF (w : V) : F' w = F w :=
    (typeARestrictOrthogonalGrassmannFunctions_injective A b) (DFunLike.congr_fun hEq w)
  have hFg (w : V) : F (ρ g w) = P g (F w) := by
    have he := hF (ρ g w)
    change P g (F (ρ g (ρ g w))) = F (ρ g w) at he
    rw [← Module.End.mul_apply, ← map_mul, hg, map_one, Module.End.one_apply] at he
    exact he.symm
  let f : ρ.IntertwiningMap P := ⟨F.toLinearMap, fun k ↦ LinearMap.ext fun w ↦ by
    change F (ρ k w) = P k (F w)
    rcases typeAOrthogonal_mem_kernel_or_translate b k with hk | hk
    · obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨k, hk⟩
      have h : ιₛ s = k := congrArg Subtype.val hs
      rw [← h]
      exact F.isIntertwining (ρ.comp ιₛ) (P.comp ιₛ) s w
    · obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective ⟨g⁻¹ * k, hk⟩
      have h : ιₛ s = g⁻¹ * k := congrArg Subtype.val hs
      have hk' : g * ιₛ s = k := by rw [h, mul_inv_cancel_left]
      rw [← hk', ρ.map_mul, P.map_mul, Module.End.mul_apply, Module.End.mul_apply, hFg]
      exact congrArg (P g) (F.isIntertwining (ρ.comp ιₛ) (P.comp ιₛ) s w)⟩
  refine ⟨f, ⟨E.symm.injective.comp hu, fun w ↦ E.apply_symm_apply (u w)⟩, ?_⟩
  intro f' hf'
  apply DFunLike.ext
  intro w
  apply typeARestrictOrthogonalGrassmannFunctions_injective A b
  exact (hf'.2 w).trans (E.apply_symm_apply (u w)).symm

end Langlands.RealCoveringGroups
