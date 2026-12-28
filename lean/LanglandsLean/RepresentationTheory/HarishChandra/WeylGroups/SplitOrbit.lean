import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerDominantCartan
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.AmbientRepresentatives
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RegularToInterior

/-! # The conjugacy relation on real split directions -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]


omit [R.IsReduced] [R.flip.IsReduced] in
set_option maxHeartbeats 2000000 in
/-- Conjugates in a common closed chamber coincide.

Blueprint: unitary_shimura.split_orbit
-/
theorem CartanChamber.dominant_conjugates {x y : Dual ℝ X}
    (hx : ∀ j ∈ b.support, 0 ≤ x (R.root j)) (hy : ∀ j ∈ b.support, 0 ≤ y (R.root j))
    {k : K} (h : P.adjoint k (e.b (C.H₀ (x,0))) = e.b (C.H₀ (y,0))) : x = y := by
  obtain ⟨D,hD⟩ := C.positive_base
  have hp (z : Dual ℝ X) (hz : ∀ j ∈ b.support, 0 ≤ z (R.root j)) (r) (hr : r ∈ D.support) :
      0 ≤ (r.val (C.Z (z,0))).re := by
    rcases hD r hr with h | ⟨m,hm,c,hc,h⟩
    · rw [h z,Complex.zero_re]
    rw [h z,Complex.ofReal_re]
    refine mul_nonneg hc ?_
    refine hm.induction_on_add hz ?_
    intro j l n hn hj hl
    rw [hn,map_add]
    exact add_nonneg hj (hz l hl)
  obtain ⟨f,hf,hk⟩ := C.inner k
  have he : f (C.Z (x,0)) = C.Z (y,0) := C.injective (by rw [← hk,C.hZ,C.hZ,h])
  have hr := C.coordinates.2.2.2
  have hh := inner_dominant_cartan C.t D f hf
    (H := C.Z (x,0)) (H' := C.Z (y,0)) he (hp x hx) (hp y hy) (hr x) (hr y)
  apply b.toWeightBasis.ext
  intro j
  obtain ⟨r,hr⟩ := C.restricted j
  rw [b.toWeightBasis_apply]
  apply Complex.ofReal_injective
  rw [← hr,← hr,hh]

omit [R.flip.IsReduced] in
set_option maxHeartbeats 1850000 in
/-- An individual conjugate on the real split subspace is a restricted Weyl translate.

Blueprint: unitary_shimura.split_orbit
-/
theorem CartanChamber.split_orbit {x y : Dual ℝ X} {k : K}
    (h : P.adjoint k (e.b (C.H₀ (x,0))) = e.b (C.H₀ (y,0))) :
    ∃ w : R.weylGroup, y = x.comp (R.weylGroupRootRep w) := by
  obtain ⟨u,hu⟩ := translate_to_closed_chamber b x
  obtain ⟨v,hv⟩ := translate_to_closed_chamber b y
  have hre (w : R.weylGroup) (z) : ∃ l, P.adjoint l (e.b (C.H₀ (z,0))) =
      e.b (C.H₀ (z.comp (R.weylGroupRootRep w),0)) := by
    obtain ⟨l,hl⟩ := C.representative w
    exact ⟨l,by rw [hl]; simp only [splitPull,LinearMap.zero_comp]⟩
  obtain ⟨l,hl⟩ := hre u x
  obtain ⟨m,hm⟩ := hre v y
  have he := C.dominant_conjugates hu hv (k := m * k * l⁻¹) (by
    rw [← hl,← hm,← End.mul_apply,← map_mul,inv_mul_cancel_right,
      map_mul,End.mul_apply,h])
  refine ⟨u * v⁻¹,?_⟩
  rw [map_mul,End.mul_eq_comp,← LinearMap.comp_assoc,he,LinearMap.comp_assoc,
    ← End.mul_eq_comp,← map_mul,mul_inv_cancel,map_one,End.one_eq_id,LinearMap.comp_id]

end Langlands.RealCoveringGroups.StandardIntegral
