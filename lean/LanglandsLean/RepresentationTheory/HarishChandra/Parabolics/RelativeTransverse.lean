import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviParabolics
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviInverse
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedInvolutions
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.FixedComplexSpan

/-! # The real transverse parameter from the derived projection -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

universe w

variable {V K C g m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m} {f : Dual ℝ V}

namespace RelativeLevi

variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e₀ p} {B : Splitting e₀ q} {o : V}
variable {I : Type*} {γ : I → Dual ℝ V} {r : I} {z : V}
  (L : RelativeLevi.{w} e₀ J (γ r))

set_option quotPrecheck false
local notation "D₀" => ((e₀.b.toLinearMap.restrictScalars ℝ).comp J)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2650000 in
/-- Project the base parameter onto the derived algebra of the wall Levi.

Blueprint: harish_chandra.relative_transverse
-/
theorem transverse (h : HasRelativeWeights D₀ γ)
    (hz : γ r z = 0) (hc : ∀ i, γ i z = 0 → i = r)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hreal : ∀ v, σ (e₀.b (J v)) = e₀.b (J v))
    (hsp : ∀ X ∈ center ℂ m, θ (e₀.b X) = -e₀.b X → ∃ v w, X = J v + Complex.I • J w)
    (ho : Opposite A B (J o)) (hp : γ r o = 1)
    (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X) :
    ∃ u : V, γ r u = 1 ∧ L.n.b (J u) ∈ derivedSeries ℂ L.l 1 := by
  have := L.Q.finite
  obtain ⟨φ,_,hj,_,hv⟩ := L.involution h hz hc θ hi hθ ht
  obtain ⟨Z,hZ,Y,hY,he⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries ℂ L.l (L.n.b (J o))
  have he := he.symm
  have hφ := negative_derived_component hZ hY he φ (hv o)
  have h₀ (U) : ∃ W, L.j.b W = σ (L.j.b U) := by
    apply (L.at_face h hz hc _).mp
    have he' : ⁅e₀.b (J z),L.j.b U⁆ = 0 := (L.at_face h hz hc _).mpr ⟨U,rfl⟩
    have h' := congrArg σ he'
    rw [hb,hreal,map_zero] at h'
    exact h'
  have h₁ : σ (L.j.b Y) = L.j.b Y :=
    real_derived_component hZ hY he L.j.faithful hσ hb h₀ (by rw [← L.inclusion,hreal])
  have h₂ (W : m) : ⁅L.n.b W,Y⁆ = 0 := by
    have h₃ : ⁅L.n.b W,L.n.b (J o)⁆ = 0 := by
      rw [← L.n.b.map_lie,← lie_skew,ho.central,neg_zero,map_zero]
    rwa [he,lie_add,show ⁅L.n.b W,Z⁆ = 0 from hZ _,zero_add] at h₃
  have hp' := hp.trans_ne one_ne_zero
  obtain ⟨X,hX⟩ := (L.inner_centralizer h hz hc hp' hp' ho Y).mp (h₂ (J o))
  have hx : X ∈ center ℂ m := by
    intro W
    apply L.n.faithful
    rw [L.n.b.map_lie,hX,h₂,map_zero]
  have ha : θ (e₀.b X) = -e₀.b X := by
    rw [L.inclusion,hX,← hj,hφ,map_neg]
  obtain ⟨v,w,hw⟩ := hsp X hx ha
  have hs : L.j.b Y ∈ Submodule.span ℂ (Set.range D₀) := by
    rw [← hX,← L.inclusion,hw,map_add,map_smul]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨v,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,rfl⟩))
  obtain ⟨u,hu⟩ := fixed_complex_span (f := D₀) (σ := σ) hreal hs h₁
  change L.j.b Y = e₀.b (J u) at hu
  rw [L.inclusion] at hu
  have hu' := L.j.faithful hu
  refine ⟨u,?_,hu' ▸ hY⟩
  have hn' : L.n.b (J (o-u)) = Z := by rw [map_sub,map_sub,← hu',he,add_sub_cancel_right]
  have ht' : γ r (o-u) = 0 := by
    by_contra hn''
    obtain ⟨W,hW⟩ := L.noncentral hn'' hn
    exact hW (by rw [hn',← lie_skew,show ⁅W,Z⁆ = 0 from hZ _,neg_zero])
  rw [map_sub,hp,sub_eq_zero] at ht'
  exact ht'.symm

end RelativeLevi

end Langlands.HarishChandra.Parabolic
