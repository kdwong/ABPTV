import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactBilinear
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.FiniteTranspose
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Separation by left invariant regular functions -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra.Parabolic

variable {K H W : Type*} [Group K] [Group H] [AddCommGroup W] [Module ℂ W]
  {G : ComplexAffineGroup K} {D : ComplexAffineGroup H} (i : H →* K)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

/-- Separation by a matrix coefficient of an equivariant projection.

Blueprint: harish_chandra.regular_separation
-/
theorem separate_orbit [Module.Finite ℂ W] {π : Representation ℂ K W}
    (hr : G.IsRational π) (hs : Representation.IsSemisimpleRepresentation (π.comp i))
    (v : W) (l : Module.Dual ℂ W) (x : K) (hv : ∀ h, l (π (i h) v) = 0)
    (hx : l (π x v) ≠ 0) :
    ∃ f : K → ℂ, G.Regular f ∧ (∀ h k, f (i h * k) = f k) ∧ f x ≠ f 1 := by
  let S : Subrepresentation (π.comp i) :=
    { toSubmodule :=
        { carrier := {w | ∀ h, l (π (i h) w) = 0}
          zero_mem' := fun _ ↦ by simp
          add_mem' := fun {w u} hw hu h ↦ by rw [map_add, map_add, hw h, hu h, add_zero]
          smul_mem' := fun c w hw h ↦ by rw [map_smul, map_smul, hw h, smul_zero] }
      apply_mem_toSubmodule := fun h w hw k ↦ by
        change l (π (i k) (π (i h) w)) = 0
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul]
        exact hw (k*h) }
  obtain ⟨p, hp⟩ := equivariant_retraction hs S
  let a := S.toSubmodule.subtype.comp p.toLinearMap
  have ha (w : W) : l (a w) = 0 := by
    have h := (show ∀ h, l (π (i h) (a w)) = 0 from (p w).property) 1
    simpa only [map_one, Module.End.one_apply] using h
  have he (h : H) (w : W) : a (π (i h) w) = π (i h) (a w) :=
    congrArg Subtype.val (p.isIntertwining _ _ h w)
  have ha₀ : a v = v := congrArg Subtype.val (hp ⟨v, hv⟩)
  have hn : π x⁻¹ (a (π x v)) - v ≠ 0 := by
    intro hz
    have hf := congrArg (π x) (sub_eq_zero.mp hz)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hf
    exact hx (hf ▸ ha (π x v))
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  let f : K → ℂ := fun k ↦ u (π k⁻¹ (a (π k v)))
  refine ⟨f, ?_, ?_, ?_⟩
  · let b := (Module.Dual.eval ℂ W).comp a
    obtain ⟨t, ht⟩ := (rational_tensor hr (rational_finite_dual hr)).2
      (v ⊗ₜ[ℂ] u) (TensorProduct.lift b)
    refine ⟨t, fun k ↦ ?_⟩
    simp only [ht, Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    rfl
  · intro h k
    dsimp only [f]
    rw [mul_inv_rev, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, he,
      ← Module.End.mul_apply (π (i h)⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · dsimp only [f]
    rw [inv_one, map_one, Module.End.one_apply, Module.End.one_apply, ha₀]
    rw [map_sub] at hu
    exact sub_ne_zero.mp hu

/-- Regular functions constant on left cosets separate distinct cosets
of a closed reductive subgroup.

Blueprint: harish_chandra.regular_separation
-/
theorem separate_cosets (φ : G.Coord →ₐ[ℂ] D.Coord)
    (hi : ∀ k a, D.point k (φ a) = G.point (i k) a)
    (hφ : Function.Surjective φ) (hD : D.IsReductive)
    (x y : K) (hx : ∀ h, i h * y ≠ x) :
    ∃ f : K → ℂ, G.Regular f ∧ (∀ h k, f (i h * k) = f k) ∧ f x ≠ f y := by
  let w := x * y⁻¹
  have ha : ∃ a : G.Coord, φ a = 0 ∧ G.point w a ≠ 0 := by
    by_contra! hh
    have ht : RingHom.ker φ.toRingHom ≤ RingHom.ker (G.point w).toRingHom :=
      fun a h ↦ hh a h
    obtain ⟨h, h'⟩ := D.point.surjective (AlgHom.liftOfSurjective φ hφ (G.point w) ht)
    have he : i h = w := by
      apply G.point.injective
      ext a
      rw [← hi, h', AlgHom.liftOfSurjective_apply]
    exact hx h (by rw [he]; simp [w])
  obtain ⟨a, ha, hw⟩ := ha
  let f : K → ℂ := fun k ↦ G.point k a
  have hf : f ∈ regularFunctions G ℂ := by
    refine ⟨⟨⊤, inferInstance, fun _ ↦ Submodule.mem_top⟩, fun l ↦ ?_⟩
    refine ⟨a * algebraMap ℂ G.Coord (l 1), fun k ↦ ?_⟩
    rw [map_mul, AlgHom.commutes]
    change f k * l 1 = l (f k)
    simpa using (map_smul l (f k) (1 : ℂ)).symm
  have hr := regularFunctions.rational_rightAction G ℂ
  obtain ⟨S, hS, hs⟩ := hr.1 ⟨f, hf⟩
  let : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule
  have hπ : G.IsRational S.toRepresentation := hr.in_coordinates S (LinearEquiv.refl ℂ S.toSubmodule)
  have ht := regularFunctions.rational_restriction i (regular_restriction i φ hi) hπ
  let v : S.toSubmodule := ⟨⟨f, hf⟩, hS⟩
  let l := (LinearMap.proj (1 : K)).comp ((regularFunctions G ℂ).subtype.comp S.toSubmodule.subtype)
  have hv (k : K) : l (S.toRepresentation k v) = G.point k a := congrArg f (one_mul k)
  obtain ⟨u, ⟨t, hu⟩, hst, hn⟩ := separate_orbit i hπ (ht.semisimple hD) v l w
    (fun h ↦ by rw [hv, ← hi, ha, map_zero]) (by rwa [hv])
  refine ⟨fun k ↦ u (k * y⁻¹), ⟨_, fun k ↦ (G.point_mul k y⁻¹ t).symm.trans (hu _)⟩,
    fun h k ↦ ?_, ?_⟩
  · simp only [mul_assoc, hst]
  · simpa only [mul_inv_cancel] using (show u (x * y⁻¹) ≠ u 1 from hn)

end Langlands.HarishChandra.Parabolic
