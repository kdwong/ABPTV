import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedRay
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientCartanWeights
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # The full set of simultaneous split weights -/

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

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 3050000 in
/-- Positive restricted roots index the lines of all nonzero split weights.

Blueprint: unitary_shimura.minimal_relative_weights
-/
theorem CartanRootData.minimal_relative_weights
    (D : Dual ℝ X →ₗ[ℝ] g) (hD : ∀ x, D x = e.b (C.H₀ (x,0)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (ht : ∀ x, θ (D x) = -D x)
    {δ : Dual ℝ X} (hδ : ∀ j ∈ b.support, 0 < δ (R.root j)) :
    HasRelativeWeights D (fun i : {j // b.IsPos j} ↦ Dual.eval ℝ X (R.root i.val)) := by
  have := P.finite
  obtain ⟨n,f,β,hf,hlin,hw⟩ := ambient_cartan_weights C.j C.hj C.t
  refine le_trans hf.ge (Submodule.span_mono ?_)
  rintro _ ⟨k,rfl⟩
  have hn := hlin.ne_zero k
  let α₀ := fun x ↦ β (C.Z (x,0)) k
  have he (x) : ⁅e.b (C.H₀ (x,0)),f k⁆ = α₀ x • f k := by
    rw [← C.hZ]
    exact hw _ k
  obtain ⟨r,hr⟩ := real_cartan_eigenvalue C.j C.hj (C.Z (δ,0))
    (C.coordinates.2.2.2 δ) hn (hw _ k)
  change α₀ δ = (r : ℂ) at hr
  rcases lt_trichotomy r 0 with h | h | h
  · have ht' (x) : ⁅e.b (C.H₀ (x,0)),θ (f k)⁆ = (-α₀ x) • θ (f k) := by
      have hh := congrArg θ (he x)
      have hm : θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)) := by rw [← hD,ht]
      rw [θ.map_lie,hm,neg_lie,map_smul,neg_eq_iff_eq_neg,← neg_smul] at hh
      exact hh
    have hθ : θ (f k) ≠ 0 := fun hz ↦ hn (θ.injective (hz.trans (map_zero θ).symm))
    obtain ⟨j,c,hj,hc,hj'⟩ := C.restricted_ray hθ (fun v ↦ -α₀ v) ht' hδ
      (by rw [hr,Complex.neg_re,Complex.ofReal_re];exact neg_pos.mpr h)
    refine ⟨(-c) • Dual.eval ℝ X (R.root j),Or.inr ⟨⟨j,hj⟩,-c,neg_ne_zero.mpr hc.ne',rfl⟩,?_⟩
    intro v
    rw [hD,he]
    change α₀ v • f k = ((-c * v (R.root j) : ℝ) : ℂ) • f k
    rw [neg_mul,Complex.ofReal_neg,← hj',neg_neg]
  · have h₀ : ⁅e.b (C.H₀ (δ,0)),f k⁆ = 0 := by rw [he,hr,h,Complex.ofReal_zero,zero_smul]
    exact ⟨0,Or.inl rfl,fun v ↦ by rw [hD,C.interior_centralizer hδ h₀ v,
      LinearMap.zero_apply,Complex.ofReal_zero,zero_smul]⟩
  obtain ⟨j,c,hj,hc,hj'⟩ := C.restricted_ray hn α₀ he hδ
    (by rw [hr,Complex.ofReal_re];exact h)
  refine ⟨c • Dual.eval ℝ X (R.root j),Or.inr ⟨⟨j,hj⟩,c,hc.ne',rfl⟩,fun v ↦ ?_⟩
  rw [hD,he,hj']
  rfl

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.minimal_relative_weights
-/
theorem CartanPresentation.minimal_relative_weights
    (D : Dual ℝ X →ₗ[ℝ] g) (hD : ∀ x, D x = e.b (C.H₀ (x,0)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (ht : ∀ x, θ (D x) = -D x)
    {δ : Dual ℝ X} (hδ : ∀ j ∈ b.support, 0 < δ (R.root j)) :
    HasRelativeWeights D (fun i : {j // b.IsPos j} ↦ Dual.eval ℝ X (R.root i.val)) :=
  C.toCartanRootData.minimal_relative_weights D hD θ ht hδ

end

end Langlands.RealCoveringGroups.StandardIntegral
