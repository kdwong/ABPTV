import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReductiveCartanMetric
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.TwistedKillingSign
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.NoncompactKillingSign
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactKillingSign
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealSpan
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeCartanTransport

/-! # Construction of the invariant Cartan metric from the split sign -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

open Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z) {σ : g →ₗ⋆[ℂ] g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 2000000 in
/-- It suffices to verify the noncompact sign on the centralizer of a split direction.

Blueprint: harish_chandra.cartan_metric_from_split
-/
theorem CompactRealForm.cartan_metric_from_split [HasCentralRadical ℂ g]
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (hk : ∀ x, θ x = x → ∃ U, P.embedding U = x)
    (hd : ∀ x, θ x = -x → x ∈ derivedSeries ℂ g 1)
    (hz : ∀ x, P.embedding x ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (ha : ∀ k X, σ (P.adjoint (M.a k) X) = P.adjoint (M.a k) (σ X))
    (hcomm : ∀ x, σ (θ x) = θ (σ x))
    {H : g} (hH : θ H = -H) (hH' : σ H = H)
    (hs : ∀ Y : g, θ Y = -Y → σ Y = Y → ⁅Y,H⁆ = 0 → 0 ≤ (killingForm ℂ g Y Y).re) :
    ∃ B : InnerProductSpace.Core ℝ g,
      (∀ k x y, B.inner (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) = B.inner x y) ∧
      ∀ z x y, B.inner ⁅z,x⁆ y = -B.inner x ⁅θ (σ z),y⁆ := by
  have := P.finite
  have hf (x) : θ x = x ↔ ∃ U, P.embedding U = x :=
    ⟨hk x,by rintro ⟨U,rfl⟩;exact hθ U⟩
  have hm (x) (hx : θ x = x) (hx' : σ x = x) : (killingForm ℂ g x x).re ≤ 0 :=
    M.killing_nonpositive ((compact_span_iff hz θ hf hσ hr x).mpr ⟨hx',hx⟩)
  have hp (x) (hx : θ x = -x) (hx' : σ x = x) : 0 ≤ (killingForm ℂ g x x).re :=
    M.noncompact_nonnegative θ hi hθ hk hd hz hσ hb hr ha hH hH' hs hx hx'
  let τ : g →ₗ⋆[ℂ] g := θ.toLinearMap.comp σ
  have ht : Function.Involutive τ := fun x ↦ by
    change θ (σ (θ (σ x))) = x
    rw [hcomm,hσ,hi]
  have hl (x y : g) : τ ⁅x,y⁆ = ⁅τ x,τ y⁆ := by
    change θ (σ ⁅x,y⁆) = ⁅θ (σ x),θ (σ y)⁆
    rw [hb,θ.map_lie]
  have he (k : M.L) (x : g) : τ (P.adjoint (M.a k) x) = P.adjoint (M.a k) (τ x) := by
    change θ (σ (P.adjoint (M.a k) x)) = P.adjoint (M.a k) (θ (σ x))
    rw [ha,compact_commutes θ hi hθ hk hd]
  exact M.reductive_cartan_metric τ ht hl he
    (twisted_complex_sign θ hi hσ (twisted_real_sign θ hi hcomm hm hp))

end Langlands.HarishChandra.Jacquet
