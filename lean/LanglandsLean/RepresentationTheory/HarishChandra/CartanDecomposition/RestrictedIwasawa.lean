import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedExtremal
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaProjection

/-! # The two minimal radicals in restricted Iwasawa coordinates -/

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

/-- Linear Iwasawa projections, restricted weights, and a coordinate system on the
quotient by the minimal parabolic, independent of the point of the chamber.

Blueprint: unitary_shimura.restricted_iwasawa
-/
structure RestrictedIwasawa (S : SplitCartan P Δ Z) (N M : Set g) where
  roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
    ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y
  X : J → g
  γ : J → U
  positive : ∀ j, γ j = 0 ∨ ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧ γ j = c • R.root h
  weights : ∀ x j, ⁅S.A x,X j⁆ = -(x (γ j) : ℂ) • X j
  opposite : M = Set.range fun j : {j // γ j ≠ 0} ↦ X j.val
  r : J → Dual ℂ g
  dual : ∀ i j, r j (X i) = if i = j then 1 else 0
  real : ∀ x k j, (r j (P.adjoint (S.compact.a k)⁻¹ (S.A x))).im = 0
  expansion : ∀ Y, ∃ V ∈ Submodule.span ℂ N, Y =
    V + (∑ i : Δ.support, (-killingForm ℂ g (S.A (S.d i)) Y) • (-S.A (R.coroot' i))) -
    ∑ j, r j Y • P.embedding (Z j)
  n : ℕ
  f : Fin n → g
  p : g →ₗ[ℂ] Fin n → ℂ
  section_p : ∀ i j, p (f i) j = if i = j then 1 else 0
  split : ∀ x y, p y = 0 → p ⁅S.A x,y⁆ = 0
  stable : ∀ Y ∈ N, ∀ y, p y = 0 → p ⁅Y,y⁆ = 0
  normalize : ∀ j i, ⁅X j,f i⁆ ∈ Submodule.span ℂ (Set.range f)
  m : ι → ℝ
  invariant : ∀ (w : R.weylGroup) i, m (R.weylGroupToPerm w i) = m i
  mult : ∀ i ∈ Δ.support, 0 < m i
  α : Fin n → ι
  c : Fin n → ℝ
  count : ∀ k, (∑ j, if α j = k then c j else 0) = if Δ.IsPos k then m k else 0
  basis_weight : ∀ x j, ⁅S.A x,f j⁆ = -((c j * x (R.root (α j)) : ℝ) : ℂ) • f j

end Langlands.RealCoveringGroups.StandardIntegral
