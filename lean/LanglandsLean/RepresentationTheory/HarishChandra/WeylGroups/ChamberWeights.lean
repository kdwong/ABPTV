import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InnerGroupCentre
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanWeightSpan
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalWeightSign
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompatibleCartans

/-! # The geometric Cartan conditions imply the ordinary weight hypotheses -/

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

/-- Innerness of the adjoint action suffices for all components.

Blueprint: unitary_shimura.chamber_weights
-/
theorem CartanChamber.central_action (k : K) :
    ∃ f : C.s →ₗ⁅ℂ⁆ C.s, (∀ X, P.adjoint k (C.j X) = C.j (f X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ C.s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp f) z.val = z.val :=
  inner_compact_centre P C.j C.inner k

set_option maxHeartbeats 1300000 in
/-- Restriction of roots implies the requisite projection of coroots.

Blueprint: unitary_shimura.chamber_weights
-/
theorem CartanChamber.coroots [Finite ι] [R.IsRootSystem] [R.IsCrystallographic] :
    ∃ B : (IsKilling.rootSystem C.t).Base,
      IsCorootProjection b B C.Z {X | ∃ Y, C.j X = P.embedding Y} := by
  obtain ⟨B,hB⟩ := C.positive_base
  obtain ⟨ha,hc,_⟩ := C.coordinates
  exact ⟨B,IsCorootProjection.of_compatible_cartans C.j C.injective C.hj B C.Z ha hc hB
    C.restricted C.decomposition C.hZ C.wallLevis⟩

set_option maxHeartbeats 1500000 in
/-- A simultaneous homogeneous spanning family of the minimal nilradical.

Blueprint: unitary_shimura.chamber_weights
-/
theorem CartanChamber.weights (ha : ∀ Z : l, ⁅a,Z⁆ = 0) :
    ∃ (n : ℕ) (T : Fin n → g) (α : Fin n → Dual ℝ X × Dual ℝ X → ℂ),
      Submodule.span ℂ (Set.range i) = Submodule.span ℂ (Set.range T) ∧
      (∀ k y, ⁅e.b (C.H₀ y),T k⁆ = α k y • T k) ∧
      ∀ k, ∃ t : ℝ, 0 ≤ t ∧ α k (C.x,0) = t := by
  have := P.finite
  obtain ⟨n,T,α,he,hT,hα⟩ := C.hr.weight_family
  have h (k y) : ⁅e.b (C.H₀ y),T k⁆ = α k y • T k := by rw [← C.hZ,hα]
  refine ⟨n,T,α,he,h,fun k ↦ ?_⟩
  have hk := h k (C.x,0)
  rw [C.h₀] at hk
  refine A.minimal_weight_sign ha (N := N) ?_ (hT.ne_zero k) hk
  rw [← C.hi,he]
  exact Submodule.subset_span (Set.mem_range_self _)

end Langlands.RealCoveringGroups.StandardIntegral
