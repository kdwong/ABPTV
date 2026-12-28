import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RootLeviCentre
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberRegular
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingMetric
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexSpanParts
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple

/-! # The negative eigenspace of the centre of the Levi -/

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



variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q}

omit [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced] in
set_option maxHeartbeats 1500000 in
/-- The simple root vectors in the Levi detect both real components.

Blueprint: unitary_shimura.central_split_coordinates
-/
theorem CartanChamber.central_vanishing (ho : Opposite A B a) {Z : l}
    (hz : Z ∈ center ℂ l) {x y : Dual ℝ X}
    (he : Z = C.H₀ (x,0) + Complex.I • C.H₀ (y,0))
    (j : ι) (hj : j ∈ J) : x (R.root j) = 0 ∧ y (R.root j) = 0 :=
  C.toCartanPresentation.toCartanRootData.central_vanishing ho hz he j hj

set_option maxHeartbeats 2000000 in
/-- The negative centre consists of complex combinations of the inducing directions.

Blueprint: unitary_shimura.central_split_coordinates
-/
theorem CartanChamber.central_split_coordinates (ho : Opposite A B a)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (Z : l) (hz : Z ∈ center ℂ l) (hZ : θ (e.b Z) = -e.b Z) :
    ∃ μ ν, Z = C.inducingDirection μ + Complex.I • C.inducingDirection ν := by
  obtain ⟨L,hL,ha⟩ := C.split_coordinates
  obtain ⟨_,_,hr⟩ := C.chamber_regular L hL ha θ hK ht hc
  obtain ⟨δ,hd,_⟩ := hc
  have he : ⁅e.b Z,L δ⁆ = 0 := by
    rw [hL,lie_neg,← e.b.map_lie,← lie_skew,
      show ⁅C.H₀ (δ,0),Z⁆ = 0 from hz _,neg_zero,map_zero,neg_zero]
  obtain ⟨x,y,hxy⟩ := complex_span_parts
    (Submodule.neg_mem (Submodule.span ℂ (Set.range L)) (hr δ hd _ hZ he))
  have he' : Z = C.H₀ (x,0) + Complex.I • C.H₀ (y,0) := by
    apply e.faithful
    rw [hL,hL,smul_neg,← neg_add,neg_inj] at hxy
    rw [map_add,map_smul,hxy]
  have h (w : Dual ℝ X) (hw : ∀ k ∈ J, w (R.root k) = 0) :
      ∃ μ, C.inducingDirection μ = C.H₀ (w,0) := by
    obtain ⟨μ,hμ⟩ := C.metric_dual.choose.surjective w
    have hm : μ ∈ leviSpace R J := by
      refine (mem_leviSpace _ _ _).mpr fun k hk ↦ ?_
      obtain ⟨d,_,hd⟩ := C.metric_dual.choose_spec.2 ⟨k,C.hx.1 hk⟩
      have hv : 2 * R.toLinearMap μ (R.coroot k) =
          d * C.metric_dual.choose μ (R.root k) := hd μ
      rw [hμ,hw k hk,mul_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left two_ne_zero
    refine ⟨⟨μ,hm⟩,?_⟩
    change C.H₀ (C.metric_dual.choose μ,0) = _
    rw [hμ]
  have hv := C.central_vanishing ho hz he'
  obtain ⟨μ,hμ⟩ := h x (fun k hk ↦ (hv k hk).1)
  obtain ⟨ν,hν⟩ := h y (fun k hk ↦ (hv k hk).2)
  exact ⟨μ,ν,by rw [hμ,hν,he']⟩

end Langlands.RealCoveringGroups.StandardIntegral
