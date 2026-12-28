import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingDirection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedComparison

/-! # Changing the presentation of the end parabolics in a Cartan refinement -/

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




variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q}

variable {p' q' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing q'] [LieAlgebra ℂ q']
  {U : Splitting e p'} {V : Splitting e q'}

set_option maxHeartbeats 2300000 in
/-- Retain all the minimal data and the split coordinates when replacing a graded splitting.

Blueprint: unitary_shimura.regrade_cartan
-/
theorem CartanChamber.regrade (h : Opposite A B a) (hu : Opposite U V a) :
    ∃ D : CartanChamber.{w₀} b J U a i N, D.H₀ = C.H₀ := by
  obtain ⟨φ,⟨hj,hr,_⟩,_⟩ := h.isGradedBy.equiv hu.isGradedBy
  have hl (X : g) (he : ∃ Y, A.j Y = X) : ∃ Y, U.j Y = X := by
    obtain ⟨Y,rfl⟩ := he
    exact ⟨φ Y,hj Y⟩
  refine ⟨{
    hi := ?_
    H' := C.H'
    S' := C.S'
    S := C.S
    hI := C.hI
    hH := hl _ C.hH
    m := C.m
    i₁ := C.i₁
    hi₁ := C.hi₁
    H₁ := C.H₁
    S₁ := C.S₁
    S₂ := C.S₂
    hJ := C.hJ
    hn₁ := C.hn₁
    I := C.I
    z := C.z
    X₀ := C.X₀
    d₀ := C.d₀
    a₀ := C.a₀
    k₀ := C.k₀
    compact := C.compact
    orthogonal := C.orthogonal
    hadapt := C.hadapt
    hX := ?_
    H₀ := C.H₀
    x := C.x
    h₀ := C.h₀
    hb := C.hb
    hx := C.hx
    simple := C.simple
    r := C.r
    wallLevis := C.wallLevis
    s := C.s
    j := C.j
    t := C.t
    Δ := C.Δ
    Z := C.Z
    hZ := C.hZ
    hr := C.hr
    ht₀ := fun X ↦ hl _ (C.ht₀ X)
    hn₀ := fun X ↦ hl _ (C.hn₀ X)
    hj := C.hj
    injective := C.injective
    inner := C.inner
    decomposition := C.decomposition
    compatible := C.compatible
    restricted := C.restricted
  },rfl⟩
  · rw [C.hi,Submodule.span_union,Submodule.span_union,h.graded_nilradical,hu.graded_nilradical]
  intro k
  obtain ⟨Y,hY,hZ⟩ := C.hX k
  exact ⟨φ Y,(hj _).trans hY,by rw [hr];exact hZ⟩

set_option maxHeartbeats 1250000 in
/-- The inverse Killing identification is independent of the presentation.

Blueprint: unitary_shimura.regrade_cartan
-/
theorem CartanChamber.same_directions [Finite ι] [R.IsRootSystem] [R.IsCrystallographic]
    (D : CartanChamber.{w₀} b J U a i N) (hD : D.H₀ = C.H₀) :
    D.inducingDirection = C.inducingDirection := by
  apply LinearMap.ext
  intro μ
  obtain ⟨ν,hν⟩ := C.metric_dual.choose.surjective (D.metric_dual.choose μ.val)
  have he : ν = μ.val := by
    by_contra hn
    obtain ⟨y,hy⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr hn)
    apply hy
    rw [map_sub,sub_eq_zero]
    have ht := C.metric_dual.choose_spec.1 ν y
    rw [hν,← hD,D.metric_dual.choose_spec.1] at ht
    exact Complex.ofReal_injective ht.symm
  change D.H₀ (D.metric_dual.choose μ.val,0) = C.H₀ (C.metric_dual.choose μ.val,0)
  rw [← hν,he,hD]

end Langlands.RealCoveringGroups.StandardIntegral
