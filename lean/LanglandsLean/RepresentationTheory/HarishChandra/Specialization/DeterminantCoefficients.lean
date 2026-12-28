import Mathlib.LinearAlgebra.Determinant
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Determinant comparison at a special parameter -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω} {A B : Ω → End ℂ U}

/-- Take the determinant over the coefficient algebra and then evaluate.

Blueprint: harish_chandra.determinant_coefficients
-/
theorem determinant_coefficients (h : ∀ v (f : Dual ℂ U), (fun z ↦ f (A z v)) ∈ R) :
    (fun z ↦ LinearMap.det (A z)) ∈ R := by
  classical
  let b := finBasis ℂ U
  let M : Matrix (Fin (finrank ℂ U)) (Fin (finrank ℂ U)) R :=
    Matrix.of fun i j ↦ ⟨_,h (b j) (b.coord i)⟩
  have he : (fun z ↦ LinearMap.det (A z)) = (M.det : Ω → ℂ) := by
    funext z
    let ev := (Pi.evalRingHom (fun _ : Ω ↦ ℂ) z).comp R.val.toRingHom
    have hm : ev.mapMatrix M = LinearMap.toMatrix b b (A z) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      rfl
    change LinearMap.det (A z) = ev M.det
    rw [RingHom.map_det,hm,LinearMap.det_toMatrix]
  rw [he]
  exact M.det.property

/-- A generically conjugate family is surjective wherever the other
family specializes to the identity.

Blueprint: harish_chandra.determinant_coefficients
-/
theorem specialized_surjective
    (hd : ∀ f : Ω → ℂ, f ∈ R → (∀ z ∈ S, f z = 0) → f x = 0)
    (ha : ∀ v (f : Dual ℂ U), (fun z ↦ f (A z v)) ∈ R)
    (hb : ∀ v (f : Dual ℂ U), (fun z ↦ f (B z v)) ∈ R)
    (he : ∀ z ∈ S, ∃ T : U ≃ₗ[ℂ] U, ∀ v, T (A z v) = B z (T v))
    (hx : ∀ v, A x v = v) : Function.Surjective (B x) := by
  have hh := hd _ (R.sub_mem (determinant_coefficients ha) (determinant_coefficients hb))
  have h₀ : LinearMap.det (A x) - LinearMap.det (B x) = 0 := by
    refine hh (fun z hz ↦ ?_)
    obtain ⟨T,hT⟩ := he z hz
    have h' : T.toLinearMap.comp (A z) = (B z).comp T.toLinearMap := LinearMap.ext hT
    have heq := congrArg LinearMap.det h'
    rw [LinearMap.det_comp,LinearMap.det_comp,mul_comm (LinearMap.det (B z))] at heq
    exact sub_eq_zero.mpr (mul_left_cancel₀ T.isUnit_det'.ne_zero heq)
  have h₁ : A x = 1 := LinearMap.ext hx
  rw [h₁,map_one,sub_eq_zero] at h₀
  have hu : IsUnit (LinearMap.det (B x)) := by rw [← h₀]; exact isUnit_one
  have hs := (LinearMap.equivOfIsUnitDet hu).surjective
  change Function.Surjective ((LinearMap.equivOfIsUnitDet hu).toLinearMap) at hs
  rwa [LinearMap.coe_equivOfIsUnitDet] at hs

end Langlands.HarishChandra
