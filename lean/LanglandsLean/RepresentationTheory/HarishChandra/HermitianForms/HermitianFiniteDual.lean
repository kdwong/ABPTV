import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient

/-! # Invariant sesquilinear forms take values in the finite dual -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {C K V : Type*} [Group C] [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  {r : C →* K}

/-- Finite-dimensional subspaces of the full dual can be tested by evaluation on vectors.

Blueprint: harish_chandra.hermitian_finite_dual
-/
theorem dual_invariant_of_dense (h : G.IsRational ρ)
    (hd : ∀ f : G.Coord, (∀ k, G.point (r k) f = 0) → f = 0)
    (U : Submodule ℂ (Dual ℂ V)) [Module.Finite ℂ U]
    (hk : ∀ k, U ≤ U.comap (ρ.dual (r k))) (k : K) :
    U ≤ U.comap (ρ.dual k) := by
  intro f hf
  change ρ.dual k f ∈ U
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U),
    Submodule.mem_dualAnnihilator]
  intro v hv
  have hz : Jacquet.inverseCoefficient h f v = 0 := by
    apply hd
    intro a
    rw [Jacquet.inverseCoefficient_point]
    exact (Submodule.mem_dualCoannihilator _).mp hv (ρ.dual (r a) f) (hk a hf)
  change f (ρ k⁻¹ v) = 0
  rw [← Jacquet.inverseCoefficient_point h,hz,map_zero]

set_option maxHeartbeats 1200000 in
/-- The image of a form invariant under the compact real form is rational and stable.

Blueprint: harish_chandra.hermitian_finite_dual
-/
theorem sesquilinear_image (h : G.IsRational ρ)
    (hd : ∀ f : G.Coord, (∀ k, G.point (r k) f = 0) → f = 0)
    (B : V →ₗ⋆[ℂ] Dual ℂ V) (hk : ∀ k v w, B (ρ (r k) v) (ρ (r k) w) = B v w) :
    ∃ T : V →ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule,
      (∀ v, (T v).val = B v) ∧ ∀ k, T.range ≤ T.range.comap (dual ρ k) := by
  have hu (U : Subrepresentation ρ) [Module.Finite ℂ U.toSubmodule] (k : K) :
      U.toSubmodule.map B ≤ (U.toSubmodule.map B).comap (ρ.dual k) := by
    have : Module.Finite ℂ (U.toSubmodule.map B) :=
      Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite ℂ U.toSubmodule›).map B)
    refine dual_invariant_of_dense h hd _ ?_ k
    rintro a _ ⟨v,hv,rfl⟩
    refine ⟨ρ (r a) v,U.apply_mem_toSubmodule _ hv,LinearMap.ext fun w ↦ ?_⟩
    have he := hk a v (ρ (r a)⁻¹ w)
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at he
    exact he
  have hf (v : V) : B v ∈ (finitePart ρ.dual).toSubmodule := by
    obtain ⟨U,hv,hU⟩ := h.1 v
    let W : Subrepresentation ρ.dual := ⟨U.toSubmodule.map B,fun k ↦ @hu U hU k⟩
    exact ⟨W,⟨v,hv,rfl⟩,Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hU).map B)⟩
  let T := B.codRestrict (finitePart ρ.dual).toSubmodule hf
  refine ⟨T,fun _ ↦ rfl,?_⟩
  rintro k _ ⟨v,rfl⟩
  obtain ⟨U,hv,hU⟩ := h.1 v
  obtain ⟨w,_,hw⟩ := hu U k (show B v ∈ U.toSubmodule.map B from ⟨v,hv,rfl⟩)
  exact ⟨w,Subtype.ext hw⟩

end Langlands.HarishChandra
