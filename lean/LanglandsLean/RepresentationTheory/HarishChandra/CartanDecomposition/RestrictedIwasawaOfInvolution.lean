import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanOfInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaGradings

/-! # The two minimal gradings, the Cartan involution and the real form -/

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

universe w₁

variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l}


set_option maxHeartbeats 2900000 in
/-- Construct the full restricted coordinates with the prescribed nilradicals and compact image.

Blueprint: unitary_shimura.restricted_iwasawa_of_involution
-/
theorem CartanChamber.restricted_iwasawa_of_involution [HasCentralRadical ℂ g]
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hf : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i', V ≠ 0 → ∀ z : ℂ, ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    {I : Type*} [Fintype I] {Z : I → P.group.Lie} (m : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ x k, σ (P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0))))
    (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    ∃ (n : ℕ) (D : Basis (Fin n) ℂ P.group.Lie) (S : SplitCartan P b D)
      (N₁ M₁ : Set g), (∀ j, D j ∈ Submodule.span ℝ (Set.range Z)) ∧
      Set.range S.compact.a = Set.range m.a ∧ (∀ y, S.A y = -e.b (C.H₀ (y,0))) ∧
      (∀ i j : b.support, R.coroot' j (S.ω i) = if i = j then 1 else 0) ∧
      Submodule.span ℂ (Set.range i) = Submodule.span ℂ M₁ ∧
      Submodule.span ℂ (Set.range i') = Submodule.span ℂ N₁ ∧
      Nonempty (RestrictedIwasawa S N₁ M₁) := by
  obtain ⟨S,rfl,hA,hω⟩ := C.split_cartan_of_involution hc m hz θ hi hK ht hσ hb had
  have had' (x k) : σ (P.adjoint (S.compact.a k)⁻¹ (S.A x)) =
      P.adjoint (S.compact.a k)⁻¹ (S.A x) := by
    rw [hA,map_neg,map_neg,had]
  obtain ⟨n,D,hr,hs,N₁,M₁,h₁,h₂,hW⟩ :=
    C.restricted_iwasawa_of_gradings (S := S) F hA hneg hc hf hω hσ hb hk had'
  exact ⟨n,D,S.changeDirections D hr hs,N₁,M₁,hr,rfl,hA,hω,h₁,h₂,hW⟩

end Langlands.RealCoveringGroups.StandardIntegral
