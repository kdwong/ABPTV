import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanMetricFromSplit
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.AdaptedDirections

/-! # The adapted bracket identities from a real Cartan decomposition -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

open Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z) {σ : g →ₗ⋆[ℂ] g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 2500000 in
/-- The paired directions are real and their differences have nonnegative weight.

Blueprint: harish_chandra.cartan_adapted_directions
-/
theorem CompactRealForm.cartan_adapted_directions [HasCentralRadical ℂ g]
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
    ∃ (I : Type) (_ : Fintype I) (u : I → P.group.Lie) (X : I → g)
      (d a : I → I → I → ℝ) (h : I) (N : CompactRealForm P.group u),
      Set.range N.a = Set.range M.a ∧
      (∀ k : K, ∃ c : I → I → ℂ, (∀ j l, (∑ i, c i j * c i l) = if j = l then 1 else 0) ∧
        ∀ i, P.adjoint k (P.embedding (u i)) = ∑ j, c i j • P.embedding (u j)) ∧
      Casimir.IsAdapted P u X d a h ∧ (∀ i, σ (X i) = X i ∧ θ (X i) = -X i) ∧
      ∀ i, ∃ r : ℝ, 0 ≤ r ∧
        ⁅H,X i - P.embedding (u i)⁆ = (r : ℂ) • (X i - P.embedding (u i)) := by
  let U := Submodule.span ℝ (Set.range fun j ↦ P.embedding (Z j))
  let W : Submodule ℝ g :=
    { carrier := {x | σ x = x ∧ θ x = -x}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change σ (x+y) = x+y ∧ θ (x+y) = -(x+y)
        rw [map_add,map_add,hx.1,hx.2,hy.1,hy.2,neg_add]
        exact ⟨rfl,rfl⟩
      smul_mem' := fun c x hx ↦ by
        change σ (c • x) = c • x ∧ θ (c • x) = -(c • x)
        rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,map_smul,hx.1,hx.2,smul_neg]
        exact ⟨rfl,rfl⟩ }
  have hf (x) : θ x = x ↔ ∃ U, P.embedding U = x :=
    ⟨hk x,by rintro ⟨U,rfl⟩;exact hθ U⟩
  have hU (x) : x ∈ U ↔ σ x = x ∧ θ x = x := compact_span_iff hz θ hf hσ hr x
  have hu (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ⁅x,y⁆ ∈ U := by
    obtain ⟨hx',hx⟩ := (hU x).mp hx
    obtain ⟨hy',hy⟩ := (hU y).mp hy
    exact (hU _).mpr ⟨by rw [hb,hx',hy'],by rw [θ.map_lie,hx,hy]⟩
  have hv (x) (hx : x ∈ U) (y) (hy : y ∈ W) : ⁅x,y⁆ ∈ W := by
    obtain ⟨hx',hx⟩ := (hU x).mp hx
    exact ⟨by rw [hb,hx',hy.1],by rw [θ.map_lie,hx,hy.2,lie_neg]⟩
  have hw (y) (hy : y ∈ W) : ⁅H,y⁆ ∈ U :=
    (hU _).mpr ⟨by rw [hb,hH',hy.1],by rw [θ.map_lie,hH,hy.2,neg_lie,lie_neg,neg_neg]⟩
  obtain ⟨B,hB,hl⟩ := M.cartan_metric_from_split θ hi hθ hk hd hz hσ hb hr ha hcomm
    hH hH' hs
  exact Casimir.adapted_directions M U W H ⟨hH',hH⟩ rfl (M.adjoint_span hz) hu hv hw B
    (fun x y ↦ by rw [hl,hH',hH,neg_lie,show B.inner x (-⁅H,y⁆) = -B.inner x ⁅H,y⁆ by
      rw [← B.conj_inner_symm,← neg_one_smul ℝ ⁅H,y⁆,B.smul_left]
      simp only [map_neg,map_one,neg_one_mul,B.conj_inner_symm],neg_neg])
    (fun k x _ y _ ↦ hB k x y)
    (fun v hv x _ y _ ↦ by rw [hl,((hU v).mp hv).1,((hU v).mp hv).2,neg_neg])

end Langlands.HarishChandra.Jacquet
