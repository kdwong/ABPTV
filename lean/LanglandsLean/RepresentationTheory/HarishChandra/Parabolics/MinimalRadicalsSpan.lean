import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitSum
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicalSum
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaRoots

/-! # The two minimal refinements imply the full restricted decomposition -/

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

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

universe w₁

variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l}

variable {N' M' : Set g} [HasCentralRadical ℂ g]

set_option maxHeartbeats 1500000 in
/-- The two minimal radicals and the split centralizer span the ambient algebra.

Blueprint: unitary_shimura.minimal_radicals_span
-/
theorem CartanChamber.minimal_radicals_span
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hC : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')
    (hi : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')
    (roots : ∀ Y ∈ N', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y) :
    Submodule.span ℂ N' ⊔ Submodule.span ℂ M' ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤ := by
  have hF (y) : S.A y = e.b (F.H₀ (y,0)) := by rw [hA,hneg,map_neg]
  refine S.radical_sum _ _ roots neg (F.minimal_split_sum (L := S.A) hi ?_)
    (C.minimal_split_sum (L := S.A) hC ?_) (F.split_in_derived hF)
  · exact fun y ↦ Submodule.subset_span ⟨y,hF y⟩
  · intro y
    rw [← neg_neg (e.b _),← hA]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨y,rfl⟩)

set_option maxHeartbeats 1700000 in
/-- The two minimal sums suffice to construct the restricted coordinates.

Blueprint: unitary_shimura.minimal_radicals_span
-/
theorem CartanChamber.restricted_iwasawa_of_sums
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hC : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')
    (hi : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')
    (hω : ∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0)
    (roots : ∀ Y ∈ N', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M', ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (had : ∀ x k, σ (P.adjoint (S.compact.a k)⁻¹ (S.A x)) =
      P.adjoint (S.compact.a k)⁻¹ (S.A x)) :
    ∃ (n : ℕ) (D : Basis (Fin n) ℂ P.group.Lie)
      (hr : ∀ j, D j ∈ Submodule.span ℝ (Set.range Z))
      (hc : ∀ V : P.group.Lie, V ∈ Submodule.span ℂ (Set.range D))
      (M₁ : Set g), Submodule.span ℂ M₁ = Submodule.span ℂ M' ∧
        Nonempty (RestrictedIwasawa (S.changeDirections D hr hc) N' M₁) :=
  C.restricted_iwasawa_of_roots F hA hneg hi hω roots neg
    (C.minimal_radicals_span F hA hneg hC hi roots neg) hσ hb hk had

end Langlands.RealCoveringGroups.StandardIntegral
