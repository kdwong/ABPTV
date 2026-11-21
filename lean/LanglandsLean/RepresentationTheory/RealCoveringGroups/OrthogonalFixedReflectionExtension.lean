import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Data.Complex.Basic

/-! # Equivalence of the two-component extensions with a fixed vector -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence on a normal subgroup of index at most two
extends to the whole group when the other coset representative
fixes a nonzero vector and its image.

Blueprint: unitary_shimura.orthogonal_fixed_reflection_extension
-/
theorem exists_representationEquiv_of_fixed_reflection
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (N : Subgroup K) [N.Normal] (r : K) (hcos : ∀ k : K, k ∈ N ∨ r⁻¹ * k ∈ N)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    [IsIrreducible (ρ.comp N.subtype)]
    (f : Equiv (ρ.comp N.subtype) (σ.comp N.subtype))
    (v : V) (hv : v ≠ 0) (hρ : ρ r v = v) (hσ : σ r (f v) = f v) :
    ∃ F : Equiv ρ σ, ∀ x : V, F x = f x := by
  let ι := N.subtype
  let C : IntertwiningMap (ρ.comp ι) (σ.comp ι) :=
    ⟨((σ r⁻¹).comp f.toLinearEquiv.toLinearMap).comp (ρ r), fun h ↦ by
      apply LinearMap.ext
      intro x
      let a : N := ⟨r * (h : K) * r⁻¹, (inferInstance : N.Normal).conj_mem _ h.property r⟩
      have ha : (a : K) * r = r * (h : K) := by
        change r * (h : K) * r⁻¹ * r = _
        simp [mul_assoc]
      have ha' : r⁻¹ * (a : K) = (h : K) * r⁻¹ := by
        change r⁻¹ * (r * (h : K) * r⁻¹) = _
        simp [← mul_assoc]
      have hρa : ρ r (ρ (h : K) x) = ρ (a : K) (ρ r x) := by
        rw [← Module.End.mul_apply, ← map_mul, ← ha, map_mul, Module.End.mul_apply]
      have hσa (y : W) : σ r⁻¹ (σ (a : K) y) = σ (h : K) (σ r⁻¹ y) := by
        rw [← Module.End.mul_apply, ← map_mul, ha', map_mul, Module.End.mul_apply]
      have hf (u : V) : f (ρ (a : K) u) = σ (a : K) (f u) :=
        f.toIntertwiningMap.isIntertwining (ρ.comp ι) (σ.comp ι) a u
      change σ r⁻¹ (f (ρ r (ρ (h : K) x))) = σ (h : K) (σ r⁻¹ (f (ρ r x)))
      rw [hρa, hf, hσa]⟩
  have hCv : C v = f v := by
    change σ r⁻¹ (f (ρ r v)) = f v
    rw [hρ]
    calc
      σ r⁻¹ (f v) = σ r⁻¹ (σ r (f v)) := congrArg (σ r⁻¹) hσ.symm
      _ = f v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  let D := C - f.toIntertwiningMap
  have hDz : D v = D 0 := by change C v - f v = _; rw [hCv, sub_self, map_zero]
  have hD : D = 0 := (IsIrreducible.injective_or_eq_zero D).resolve_left (fun h ↦ hv (h hDz))
  have hEq : C = f.toIntertwiningMap := sub_eq_zero.mp hD
  have hreflect (x : V) : f (ρ r x) = σ r (f x) := by
    have he := congrArg (σ r) (DFunLike.congr_fun hEq x)
    change σ r (σ r⁻¹ (f (ρ r x))) = σ r (f x) at he
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
  refine ⟨Representation.Equiv.mk f.toLinearEquiv (fun g ↦ LinearMap.ext fun x ↦ ?_), fun _ ↦ rfl⟩
  rcases hcos g with hg | hg
  · exact f.toIntertwiningMap.isIntertwining (ρ.comp ι) (σ.comp ι) ⟨g, hg⟩ x
  · let k : N := ⟨r⁻¹ * g, hg⟩
    have h : r * (k : K) = g := mul_inv_cancel_left r g
    have hsub (y : V) : f (ρ (k : K) y) = σ (k : K) (f y) :=
      f.toIntertwiningMap.isIntertwining (ρ.comp ι) (σ.comp ι) k y
    change f (ρ g x) = σ g (f x)
    calc
      f (ρ g x) = f (ρ (r * (k : K)) x) := congrArg (fun t : K ↦ f (ρ t x)) h.symm
      _ = f (ρ r (ρ (k : K) x)) := by rw [map_mul, Module.End.mul_apply]
      _ = σ r (σ (k : K) (f x)) := by rw [hreflect, hsub]
      _ = σ (r * (k : K)) (f x) :=
        congrArg (fun A : Module.End ℂ W ↦ A (f x)) (σ.map_mul r (k : K)).symm
      _ = σ g (f x) := congrArg (fun t : K ↦ σ t (f x)) h

end Langlands.RealCoveringGroups
