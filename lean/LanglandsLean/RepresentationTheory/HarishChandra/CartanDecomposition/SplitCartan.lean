import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactConvexity
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylMaximum

/-! # Restricted Weyl action in split Cartan coordinates -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

/-- Split coordinates, compact real form, and the restricted normalizer action.

Blueprint: unitary_shimura.split_cartan
-/
structure SplitCartan (P : HarishChandraPair K g) (Δ : R.Base) (Z : J → P.group.Lie) where
  compact : CompactRealForm P.group Z
  p : Submodule ℂ g
  t : Submodule ℂ g
  decompose : ∀ X, ∃ Y V, V ∈ p ∧ X = P.embedding Y + V
  orthogonal : ∀ x ∈ p, ∀ Z, killingForm ℂ g x (P.embedding Z) = 0
  bracket : ∀ x ∈ p, ∀ y ∈ p, ∃ Z, ⁅x,y⁆ = P.embedding Z
  span : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j))
  stable : ∀ k, ∀ z ∈ p, P.adjoint (compact.a k) z ∈ p
  sub : t ≤ p
  abelian : ∀ x ∈ t, ∀ y ∈ t, ⁅x,y⁆ = 0
  A : Dual ℝ U →ₗ[ℝ] g
  split : ∀ x, A x ∈ t
  regular : ∀ x : Dual ℝ U, (∀ j ∈ Δ.support, 0 < x (R.root j)) →
    ∀ y ∈ p, ⁅y,A x⁆ = 0 → y ∈ t
  n : ℕ
  f : Fin n → g
  spans : Submodule.span ℂ (Set.range f) = ⊤
  β : Dual ℝ U → Fin n → ℂ
  weights : ∀ x j, ⁅A x,f j⁆ = β x j • f j
  d : Δ.support → Dual ℝ U
  ω : Δ.support → U
  dominant : ∀ i j, j ∈ Δ.support → 0 ≤ R.coroot' j (ω i)
  metric : ∀ i x, killingForm ℂ g (A (d i)) (A x) = ((x (ω i) : ℝ) : ℂ)
  real : ∀ x y k, (killingForm ℂ g (A y) (P.adjoint (compact.a k)⁻¹ (A x))).im = 0
  normalizer : ∀ k, (∀ z ∈ t, P.adjoint (compact.a k) z ∈ t) →
    ∃ w : R.weylGroup, ∀ i x,
      killingForm ℂ g (A (d i)) (P.adjoint (compact.a k)⁻¹ (A x)) = ((x (w • ω i) : ℝ) : ℂ)

end Langlands.RealCoveringGroups.StandardIntegral
