import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootSplitMaps
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationReflections
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationFixedFace
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RegularSplitSign
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedSemisimple

/-! # The noncompact part of the Levi centre is fixed pointwise -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q}

set_option maxHeartbeats 1450000 in
/-- Test the two split components against each simple restricted weight in the Levi.

Blueprint: unitary_shimura.root_levi_centre
-/
theorem CartanRootData.central_vanishing (ho : Opposite A B a) {Z : l}
    (hz : Z ∈ center ℂ l) {x y : Dual ℝ X}
    (he : Z = C.H₀ (x,0) + Complex.I • C.H₀ (y,0))
    (j : ι) (hj : j ∈ J) : x (R.root j) = 0 ∧ y (R.root j) = 0 := by
  obtain ⟨V,hn,hv⟩ := C.simple_root_space ⟨j,C.hx.1 hj⟩
  have ha : ⁅e.b a,V⁆ = 0 := by
    have h := hv C.x
    rw [C.h₀,show C.x (R.root j) = 0 from C.hx.2.1 j hj,Complex.ofReal_zero,zero_smul] at h
    exact h
  obtain ⟨Y,hY⟩ := (ho.centralizer _).mp ha
  have hc : ⁅e.b Z,V⁆ = 0 := by
    rw [hY,← e.b.map_lie,← lie_skew,show ⁅Y,Z⁆ = 0 from hz Y,neg_zero,map_zero]
  rw [he,map_add,map_smul,add_lie,smul_lie,hv,hv,smul_smul,← add_smul] at hc
  have h₀ := (smul_eq_zero.mp hc).resolve_right hn
  exact ⟨by simpa using congrArg Complex.re h₀,by simpa using congrArg Complex.im h₀⟩

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic]

set_option maxHeartbeats 2350000 in
/-- Every component fixes the entire negative part of the Levi centre.

Blueprint: unitary_shimura.root_levi_centre
-/
theorem CartanRootData.levi_negative_fixed (ho : Opposite A B a)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {δ : Dual ℝ X} (hp : LinearMap.range i.toLinearMap = positivePart (e.b (C.H₀ (δ,0))))
    (Z : l) (hz : Z ∈ center ℂ l) (hZ : θ (e.b Z) = -e.b Z) (k : H) :
    Q.adjoint k Z = Z := by
  obtain ⟨D,E,hD,hE,_,ha⟩ := C.split_maps
  have hm (v) : E v = e.b (C.H₀ (v,0)) := by rw [hE,hD]
  have hh : ⁅E δ,e.b Z⁆ = 0 := by
    rw [hE,← e.b.map_lie,show ⁅D δ,Z⁆ = 0 from hz _,map_zero]
  rw [← hm] at hp
  obtain ⟨x,y,hxy⟩ := negative_split_centralizer δ ha θ hK (fun v ↦ by rw [hm,ht])
    (C.positive_sum hD hE hp) (e.b Z) hZ hh
  rw [hm,hm] at hxy
  have he : Z = C.H₀ (x,0) + Complex.I • C.H₀ (y,0) := e.faithful (by
    rw [map_add,map_smul,hxy])
  have hv := C.central_vanishing ho hz he
  have hk : P.adjoint (e.i k) (e.b (C.H₀ (C.x,0))) = e.b (C.H₀ (C.x,0)) := by
    rw [C.h₀,e.equivariant,ho.fixed]
  apply e.faithful
  rw [← e.equivariant,hxy,map_add,map_smul,
    C.fixed_face C.hx (fun j hj ↦ (hv j hj).1) hk,C.fixed_face C.hx (fun j hj ↦ (hv j hj).2) hk]

end Langlands.RealCoveringGroups.StandardIntegral
