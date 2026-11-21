import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Orthogonality to a compact type of multiplicity one -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A compact subrepresentation that omits the image of an occurring
type of multiplicity one is orthogonal to that image.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem inner_compactType_eq_zero_of_not_le
    {K U V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ K V) (τ : Representation ℂ K U)
    (hlf : IsLocallyFinite ρ)
    (hK : ∀ k v w, inner ℂ (ρ k v) (ρ k w) = inner ℂ v w)
    (f : τ.IntertwiningMap ρ) (hf : f ≠ 0)
    (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (R : Subrepresentation ρ) (hR : ¬ ∀ u, f u ∈ R.toSubmodule)
    (u : U) (v : V) (hv : v ∈ R.toSubmodule) :
    inner ℂ (f u) v = 0 := by
  obtain ⟨T, hvT, hT⟩ := hlf v
  let S := T ⊓ R
  have hST : S.toSubmodule ≤ T.toSubmodule := show S ≤ T from inf_le_left
  have hSR : S.toSubmodule ≤ R.toSubmodule := show S ≤ R from inf_le_right
  let : FiniteDimensional ℂ T.toSubmodule := hT
  let : FiniteDimensional ℂ S.toSubmodule :=
    FiniteDimensional.of_injective (Submodule.inclusion hST) (Submodule.inclusion_injective _)
  let : CompleteSpace S.toSubmodule := FiniteDimensional.complete ℂ _
  let P := S.toSubmodule.orthogonalProjectionOnto.toLinearMap
  have hP (x : V) (s : S.toSubmodule) : inner ℂ (P x) s = inner ℂ x (s : V) :=
    S.toSubmodule.inner_orthogonalProjectionOnto_eq_of_mem_right s x
  have hI (k : K) (x : V) : P (ρ k x) = S.toRepresentation k (P x) := by
    apply ext_inner_right ℂ
    intro s
    let t := S.toRepresentation k⁻¹ s
    have ht : ρ k (t : V) = (s : V) := by
      change ρ k (ρ k⁻¹ (s : V)) = (s : V)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    calc
      _ = inner ℂ (ρ k x) (s : V) := hP _ _
      _ = inner ℂ x (t : V) := by rw [← ht, hK]
      _ = inner ℂ (P x) t := (hP _ _).symm
      _ = _ := by
        change inner ℂ (P x : V) (t : V) = inner ℂ (ρ k (P x : V)) (s : V)
        rw [← ht, hK]
  let J : τ.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype.comp (P.comp f.toLinearMap), fun k ↦ by
      apply LinearMap.ext
      intro x
      change (P (f (τ k x)) : V) = ρ k (P (f x) : V)
      rw [f.isIntertwining, hI]
      rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp hm J
  have hcx (x : U) : (P (f x) : V) = c • f x := (DFunLike.congr_fun hc x).symm
  have hc₀ : c = 0 := by
    by_contra hne
    apply hR
    intro x
    have hx := hSR (P (f x)).property
    rw [hcx] at hx
    have he := R.toSubmodule.smul_mem c⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at he
  let w : S.toSubmodule := ⟨v, ⟨hvT, hv⟩⟩
  have hzero : P (f u) = 0 := by
    apply Subtype.ext
    simp only [hcx, hc₀, zero_smul, Submodule.coe_zero]
  rw [← hP (f u) w, hzero, inner_zero_left]

end Langlands.RealCoveringGroups
