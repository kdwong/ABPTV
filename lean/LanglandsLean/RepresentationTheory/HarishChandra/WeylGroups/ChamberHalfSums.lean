import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberTrace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfSumConjugation

/-! # Computing the two real normalized exponents -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p q u : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {B : Splitting e q} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N M : Set l} {u' : Type*} [LieRing u'] [LieAlgebra ℂ u'] {i' : u' →ₗ⁅ℂ⁆ g}

variable (C : CartanChamber.{w₀} b J A a i N)
  (F : CartanChamber.{w₁} b J B (-a) i' M)
include C F

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2100000 in
/-- The two real exponents agree after reversing the split directions.

Blueprint: unitary_shimura.chamber_half_sums
-/
theorem CartanChamber.normalization [R.IsRootSystem] [R.IsCrystallographic] (ho : Opposite A B a)
    {ξ ρM : X} (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    (k : H) (D : Dual ℝ X → Dual ℝ X) (hD : Function.Surjective D)
    (hr : ∀ y, D y ρM = y ρM)
    (hH : ∀ y, Q.adjoint k (C.H₀ (y,0)) = F.H₀ (D y,0))
    (he : Submodule.span ℂ (Q.adjoint k '' N) = Submodule.span ℂ M)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hξ : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ))
    (ν₀ : LieCharacter ℂ l) (hν : ∀ y, (ν₀ (C.H₀ (y,0))).re = 0) :
    (∀ y : Dual ℝ X, (-(ν₀ (C.H₀ (y,0)) +
      killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0)))) + halfTrace A.r (A.t (C.H₀ (y,0))) -
      C.normalizedTrace.r (y,0)).re = -y ξ - y ρM) ∧
    (∀ y : Dual ℝ X, (ν₀ (F.H₀ (y,0)) +
      killingForm ℂ g (e.b a) (e.b (F.H₀ (y,0))) + halfTrace B.r (B.t (F.H₀ (y,0))) -
      F.normalizedTrace.r (y,0)).re = -y ξ - y ρM) := by
  have hρ' : IsNilradicalHalfSum M (fun y ↦ F.H₀ (y,0)) ρM :=
    hρ.transport Q k D hD hr hH he
  have hsub (x y z : ℂ) : x + y - (y + z) = x - z := by abel
  constructor
  · intro y
    rw [C.half_trace ho hρ,hξ,hsub,Complex.sub_re,Complex.neg_re,
      Complex.add_re,hν,zero_add,Complex.ofReal_re,Complex.ofReal_re]
  · intro y
    rw [F.half_trace ho.symm hρ',hsub,hneg,map_neg,map_neg,
      map_neg,hξ,Complex.sub_re,Complex.add_re,Complex.neg_re,hν,neg_zero,zero_add,
      Complex.neg_re,Complex.ofReal_re,Complex.ofReal_re]

end Langlands.RealCoveringGroups.StandardIntegral
