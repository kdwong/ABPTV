import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RegularCentralizer
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RecognizeRootRay
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanEigenvalue

/-! # A restricted weight positive on one interior grading -/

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

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 2100000 in
/-- A simultaneous weight of positive sign lies on a positive restricted root ray.

Blueprint: unitary_shimura.restricted_ray
-/
theorem CartanRootData.restricted_ray {V : g} (hv : V ≠ 0)
    (β : Dual ℝ X → ℂ) (hβ : ∀ y, ⁅e.b (C.H₀ (y,0)),V⁆ = β y • V)
    {δ : Dual ℝ X} (hd : ∀ j ∈ b.support, 0 < δ (R.root j)) (hp : 0 < (β δ).re) :
    ∃ i : ι, ∃ c : ℝ, b.IsPos i ∧ 0 < c ∧ ∀ y, β y = ((c * y (R.root i) : ℝ) : ℂ) := by
  obtain ⟨h₁,h₂,_,hr⟩ := C.coordinates
  have he (y) : ⁅C.j (C.Z (y,0)),V⁆ = β y • V := by rw [C.hZ,hβ]
  have ha (y z) : C.Z (y+z,0) = C.Z (y,0) + C.Z (z,0) :=
    sub_eq_iff_eq_add.mp (by rw [← h₁,add_sub_cancel_right])
  have hs (y z) : β (y+z) = β y + β z := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← he,ha,add_smul,← he,← he]
    change ⁅C.j ((C.Z (y,0)).val + (C.Z (z,0)).val),V⁆ = _
    rw [map_add,add_lie]
  have hm (t : ℝ) (y) : β (t • y) = (t : ℂ) * β y := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← he,h₂,← smul_smul,← he]
    change ⁅C.j ((t : ℂ) • (C.Z (y,0)).val),V⁆ = _
    rw [map_smul,smul_lie]
  let f : Dual ℝ (Dual ℝ X) :=
    { toFun := fun y ↦ (β y).re
      map_add' := fun y z ↦ by rw [hs,Complex.add_re]
      map_smul' := fun t y ↦ by
        rw [hm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        rfl }
  have hf (x) : β x = (f x : ℂ) := by
    obtain ⟨r,h⟩ := real_cartan_eigenvalue C.j C.hj (C.Z (x,0)) (hr x) hv (he x)
    change β x = ((β x).re : ℂ)
    rw [h,Complex.ofReal_re]
  have hn (x : Dual ℝ X) (hx : ∀ i, x (R.root i) ≠ 0) : f x ≠ 0 := by
    intro h
    have h₀ := C.regular_centralizer hx (V := V) (by rw [hβ,hf,h,Complex.ofReal_zero,zero_smul]) δ
    rw [hβ] at h₀
    have h' : β δ = 0 := smul_left_injective ℂ hv (h₀.trans (zero_smul ℂ V).symm)
    rw [h',Complex.zero_re] at hp
    exact lt_irrefl _ hp
  obtain ⟨i,c,hi,hc,h⟩ := recognize_root_ray f hd hp hn
  exact ⟨i,c,hi,hc,fun y ↦ by rw [hf,h]⟩

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.restricted_ray
-/
theorem CartanPresentation.restricted_ray {V : g} (hv : V ≠ 0)
    (β : Dual ℝ X → ℂ) (hβ : ∀ y, ⁅e.b (C.H₀ (y,0)),V⁆ = β y • V)
    {δ : Dual ℝ X} (hd : ∀ j ∈ b.support, 0 < δ (R.root j)) (hp : 0 < (β δ).re) :
    ∃ i : ι, ∃ c : ℝ, b.IsPos i ∧ 0 < c ∧ ∀ y, β y = ((c * y (R.root i) : ℝ) : ℂ) :=
  C.toCartanRootData.restricted_ray hv β hβ hd hp

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.restricted_ray
-/
theorem CartanChamber.restricted_ray {V : g} (hv : V ≠ 0)
    (β : Dual ℝ X → ℂ) (hβ : ∀ y, ⁅e.b (C.H₀ (y,0)),V⁆ = β y • V)
    {δ : Dual ℝ X} (hd : ∀ j ∈ b.support, 0 < δ (R.root j)) (hp : 0 < (β δ).re) :
    ∃ i : ι, ∃ c : ℝ, b.IsPos i ∧ 0 < c ∧ ∀ y, β y = ((c * y (R.root i) : ℝ) : ℂ) :=
  C.toCartanPresentation.restricted_ray hv β hβ hd hp

end Langlands.RealCoveringGroups.StandardIntegral
