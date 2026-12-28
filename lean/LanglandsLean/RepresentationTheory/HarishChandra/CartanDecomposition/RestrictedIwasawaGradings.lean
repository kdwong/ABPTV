import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRadicalsSpan
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedMinimalRadical

/-! # The restricted coordinates from two interior gradings -/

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

variable [HasCentralRadical ℂ g]

set_option maxHeartbeats 1850000 in
/-- The positive grading of each minimal radical suffices to obtain the full restricted data.

Blueprint: unitary_shimura.restricted_iwasawa_gradings
-/
theorem CartanChamber.restricted_iwasawa_of_gradings
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hf : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i', V ≠ 0 → ∀ z : ℂ, ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hω : ∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0)
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (had : ∀ x k, σ (P.adjoint (S.compact.a k)⁻¹ (S.A x)) =
      P.adjoint (S.compact.a k)⁻¹ (S.A x)) :
    ∃ (n : ℕ) (D : Basis (Fin n) ℂ P.group.Lie)
      (hr : ∀ j, D j ∈ Submodule.span ℝ (Set.range Z))
      (hc : ∀ V : P.group.Lie, V ∈ Submodule.span ℂ (Set.range D))
      (N₁ M₁ : Set g), Submodule.span ℂ (Set.range i) = Submodule.span ℂ M₁ ∧
      Submodule.span ℂ (Set.range i') = Submodule.span ℂ N₁ ∧
      Nonempty (RestrictedIwasawa (S.changeDirections D hr hc) N₁ M₁) := by
  obtain ⟨M',hM,hm⟩ := C.graded_minimal_radical hc
  obtain ⟨N',hN,hn⟩ := F.graded_minimal_radical hf
  have hF (y) : S.A y = e.b (F.H₀ (y,0)) := by rw [hA,hneg,map_neg]
  have h₁ (V) (hv : V ∈ N') : ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ y, ⁅S.A y,V⁆ = ((c * y (R.root h) : ℝ) : ℂ) • V := by
    obtain ⟨h,c,hh,ht,hw⟩ := hn V hv
    exact ⟨h,c,hh,ht,fun y ↦ by rw [hF,hw]⟩
  have h₂ (V) (hv : V ∈ M') : ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ y, ⁅S.A y,V⁆ = -((c * y (R.root h) : ℝ) : ℂ) • V := by
    obtain ⟨h,c,hh,ht,hw⟩ := hm V hv
    exact ⟨h,c,hh,ht,fun y ↦ by rw [hA,neg_lie,hw,neg_smul]⟩
  obtain ⟨n,D,hr,hs,M₁,he,hW⟩ := C.restricted_iwasawa_of_sums F hA hneg hM hN hω
    h₁ h₂ hσ hb hk had
  exact ⟨n,D,hr,hs,N',M₁,hM.trans he.symm,hN,hW⟩

end Langlands.RealCoveringGroups.StandardIntegral
