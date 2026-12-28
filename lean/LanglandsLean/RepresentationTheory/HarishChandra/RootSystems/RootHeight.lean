import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootSplitMaps
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IntegralCartanDifference

/-! # An integral split grading from a compatible absolute base -/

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

set_option maxHeartbeats 1550000 in
/-- The Cartan involution preserves the embedded Cartan and doubles its split projection
upon subtraction.

Blueprint: unitary_shimura.root_height
-/
theorem CartanRootData.cartan_difference
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0))) (U : C.t) :
    (∃ U' : C.t, C.j U' = θ (C.j U)) ∧
      ∃ x y, C.j U - θ (C.j U) = (2 : ℂ) • e.b (C.H₀ (x,y)) := by
  obtain ⟨W,⟨Z,hZ⟩,x,y,h⟩ := C.decomposition U
  have he : U = W + C.Z (x,y) := by rw [C.coordinates.2.2.1,← add_assoc,h]
  have hh : θ (e.b (C.H₀ (x,y))) = -e.b (C.H₀ (x,y)) := by
    rw [C.complex_coordinates,map_add,map_smul,ht,ht,smul_neg,neg_add]
  have he' : C.j U = P.embedding Z + e.b (C.H₀ (x,y)) := by
    rw [he]
    change C.j (W.val + (C.Z (x,y)).val) = _
    rw [map_add,hZ,C.hZ]
  refine ⟨⟨W - C.Z (x,y),?_⟩,x,y,?_⟩
  · change C.j (W.val - (C.Z (x,y)).val) = _
    rw [map_sub,hZ,C.hZ,he',map_add,hK,hh,sub_eq_add_neg]
  rw [he',map_add,hK,hh,add_sub_add_left_eq_sub,sub_neg_eq_add,two_smul]

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 2650000 in
/-- Integral positive eigenvalues follow from an ordinary real grading.

Blueprint: unitary_shimura.root_height
-/
theorem CartanRootData.root_height {D : Dual ℝ X →ₗ[ℝ] l}
    (hD : ∀ x, D x = C.H₀ (x,0))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) :
    ∃ T ∈ Submodule.span ℂ (Set.range D),
      LinearMap.range i.toLinearMap = positivePart (e.b T) ∧
      ∀ V : g, V ≠ 0 → ∀ r : ℝ, 0 < r → ⁅e.b T,V⁆ = (r : ℂ) • V →
        ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ) := by
  have := P.finite
  obtain ⟨δ,hδ,hδ'⟩ := hc
  obtain ⟨B,hB⟩ := C.positive_base
  let H := C.Z (δ,0)
  have hp (k) (hk : k ∈ B.support) : 0 ≤ (k.val H).re := by
    rcases hB k hk with h|⟨j,hj,c,hc',h⟩
    · rw [show k.val H = 0 from h δ,Complex.zero_re]
    unfold H
    rw [h,Complex.ofReal_re]
    exact mul_nonneg hc' (restricted_strict hδ hj).le
  have hm (U : C.t) (V : g) (hv : ⁅C.j H,V⁆ = 0) : ⁅C.j U - θ (C.j U),V⁆ = 0 := by
    obtain ⟨x,y,h⟩ := (C.cartan_difference θ hK ht U).2
    have hv' : ⁅e.b (C.H₀ (δ,0)),V⁆ = 0 := by rw [← C.hZ];exact hv
    have h₁ := C.interior_centralizer hδ hv'
    rw [h,smul_lie,C.complex_coordinates,add_lie,smul_lie,h₁,h₁,smul_zero,add_zero,smul_zero]
  obtain ⟨Λ,hΛ⟩ := integral_cartan_difference C.j C.injective C.hj B H hp
    (C.coordinates.2.2.2 δ) θ hi (by unfold H;rw [C.hZ,ht])
    (fun U ↦ (C.cartan_difference θ hK ht U).1) hm
  obtain ⟨x,y,hxy⟩ := (C.cartan_difference θ hK ht Λ).2
  refine ⟨(2 : ℂ) • C.H₀ (x,y),?_,?_,?_⟩
  · rw [C.complex_split_levi hD]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨x,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)))
  · rw [C.minimal_positive_space θ hK ht ⟨δ,hδ,hδ'⟩ hδ,map_smul,← hxy,hΛ.1]
    unfold H
    rw [C.hZ]
  rw [map_smul,← hxy]
  exact hΛ.2

end Langlands.RealCoveringGroups.StandardIntegral
