import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.FixedComplexSpan
import Mathlib.Algebra.Module.Submodule.Union

/-! # The normalizer action on the full space of real split directions -/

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


omit [R.flip.IsReduced] in
set_option maxHeartbeats 2300000 in
/-- In the real normalizer one Weyl element works in every direction.

Blueprint: unitary_shimura.split_normalizer
-/
theorem CartanChamber.split_normalizer
    (L : Dual ℝ X →ₗ[ℝ] g) (hL : ∀ x, L x = -e.b (C.H₀ (x,0)))
    (k : K) (hk : ∀ z ∈ Submodule.span ℂ (Set.range L),
      P.adjoint k z ∈ Submodule.span ℂ (Set.range L))
    {σ : g →ₗ⋆[ℂ] g} (hs : ∀ x, σ (L x) = L x)
    (hσ : ∀ x, σ (P.adjoint k⁻¹ (L x)) = P.adjoint k⁻¹ (L x)) :
    ∃ w : R.weylGroup, ∀ x, P.adjoint k⁻¹ (L x) = L (x.comp (R.weylGroupRootRep w)) := by
  have := P.finite
  let T := Submodule.span ℂ (Set.range L)
  let D := (P.adjoint k).restrict (p := T) (fun z hz ↦ hk z hz)
  have hi : Function.Injective D := by
    intro z y he
    have hh : P.adjoint k z.val = P.adjoint k y.val := congrArg Subtype.val he
    apply Subtype.ext
    simpa only [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] using
      congrArg (P.adjoint k⁻¹) hh
  have he (x) : P.adjoint k⁻¹ (L x) ∈ T := by
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi
      (⟨L x,Submodule.subset_span (Set.mem_range_self x)⟩ : T)
    have hz : P.adjoint k y.val = L x := congrArg Subtype.val hy
    rw [← hz,← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
    exact y.property
  let d := ((P.adjoint k⁻¹).restrictScalars ℝ).comp L
  let f (w : R.weylGroup) := L.comp (Module.Dual.transpose (R.weylGroupRootRep w))
  let U (w) := LinearMap.ker (d - f w)
  have hex (x) : ∃ w, x ∈ U w := by
    obtain ⟨y,hy⟩ := fixed_complex_span hs (he x) (hσ x)
    have hr : P.adjoint k⁻¹ (e.b (C.H₀ (x,0))) = e.b (C.H₀ (y,0)) := by
      rw [hL,hL,map_neg,neg_inj] at hy
      exact hy
    obtain ⟨w,rfl⟩ := C.split_orbit hr
    exact ⟨w,LinearMap.mem_ker.mpr (sub_eq_zero.mpr hy)⟩
  have := RootPairing.finite_weylGroup R
  have ht : ∃ w, U w = ⊤ := by
    by_contra! hn
    obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U hn
    obtain ⟨w,hw⟩ := hex x
    exact hx w hw
  obtain ⟨w,hw⟩ := ht
  refine ⟨w,fun x ↦ ?_⟩
  have hx : x ∈ U w := hw.symm ▸ Submodule.mem_top
  have hm := LinearMap.mem_ker.mp hx
  rw [LinearMap.sub_apply,sub_eq_zero] at hm
  exact hm

end Langlands.RealCoveringGroups.StandardIntegral
