import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralAnti
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeTransverse
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeWallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AdjacentFace

/-! # The common Levi pair suffices at an adjacent crossing -/

noncomputable section

open scoped Classical
open Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

universe w

variable {g : Type w} {V K C m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m}
variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e₀ p} {B : Splitting e₀ q} {o : V}
  {p₁ q₁ : Type*} [LieRing p₁] [LieAlgebra ℂ p₁] [LieRing q₁] [LieAlgebra ℂ q₁]
  {A₁ : Splitting e₀ p₁} {B₁ : Splitting e₀ q₁} {x y : V}
variable {I : Type*} {γ : I → Dual ℝ V} {r : I}
  (L : RelativeLevi.{w} e₀ J (γ r))

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

set_option quotPrecheck false
local notation "D₀" => ((e₀.b.toLinearMap.restrictScalars ℝ).comp J)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
include L

set_option maxHeartbeats 3100000 in
/-- The derived direction and inverse images are determined by the relative geometry.

Blueprint: unitary_shimura.wall_from_centralizer
-/
theorem wall_at_face {z : V} [HasCentralRadical ℂ m]
    (h : HasRelativeWeights D₀ γ)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hreal : ∀ v, σ (e₀.b (J v)) = e₀.b (J v))
    (hsp : ∀ X ∈ center ℂ m, θ (e₀.b X) = -e₀.b X → ∃ v w, X = J v + Complex.I • J w)
    (ho : Opposite A B (J o))
    (hst : ∀ k, P.adjoint k (e₀.b (J o)) = e₀.b (J o) → ∃ h, k = e₀.i h)
    (hp : γ r o = 1) (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X)
    (hr : 0 < γ r x) (hr' : γ r y < 0) (hz : γ r z = 0)
    (he : ∀ i, i ≠ r → 0 < γ i x * γ i z ∧ 0 < γ i y * γ i z)
    (hA : A₁.IsGradedBy (J x)) (hB : B₁.IsGradedBy (J y)) :
    ∃ W : WallLevi.{w} A₁ B₁ (splitExtension J) (complexWall (γ r)),
      Set.range W.e.i = Set.range L.j.i := by
  have hc (i) (hi' : γ i z = 0) : i = r := by
    by_contra hne
    have h' := (he i hne).1
    rw [hi',mul_zero] at h'
    exact (lt_irrefl 0) h'
  obtain ⟨u,hu,hd⟩ := L.transverse h hz hc θ hi hθ ht hσ hb hreal hsp ho hp hn
  have hl (X : g) : ⁅e₀.b (J o),X⁆ = 0 ↔ ∃ Y, e₀.b Y = X := by
    rw [ho.centralizer]
    exact exists_congr fun _ ↦ eq_comm
  obtain ⟨φ,hφ,hj,hK⟩ := restrict_cartan hl A.compact_intersection θ hi hθ (ht o)
  have hm : ∀ X ∈ center ℂ m, φ X = -X → ∃ w, X = splitExtension J w := by
    intro X hx he
    obtain ⟨v,w,hw⟩ := hsp X hx (by rw [← hj,he,map_neg])
    exact ⟨(1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w,by
      rw [map_add,splitExtension_tmul,splitExtension_tmul,one_smul,hw]⟩
  exact relative_wall_levi_image L h hf ha θ hi hθ ht ho hst hp hn
    (central_anti_decomposition φ hφ hK (splitExtension J) hm) hu hd hr hr' hz he hA hB

set_option maxHeartbeats 3100000 in
/-- The sign conditions for adjacent chambers suffice.

Blueprint: unitary_shimura.wall_from_centralizer
-/
theorem wall_from_centralizer [DecidableEq I] [HasCentralRadical ℂ m]
    {s t : SignChamber γ} (h : HasRelativeWeights D₀ γ)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hreal : ∀ v, σ (e₀.b (J v)) = e₀.b (J v))
    (hsp : ∀ X ∈ center ℂ m, θ (e₀.b X) = -e₀.b X → ∃ v w, X = J v + Complex.I • J w)
    (ho : Opposite A B (J o))
    (hst : ∀ k, P.adjoint k (e₀.b (J o)) = e₀.b (J o) → ∃ h, k = e₀.i h)
    (hp : γ r o = 1) (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X)
    (hx : ∀ i, γ i x ≠ 0) (hs : ∀ i, i ∈ s.val ↔ γ i x < 0)
    (hy : ∀ i, γ i y ≠ 0) (ht' : ∀ i, i ∈ t.val ↔ γ i y < 0)
    (h₁ : s.val ⊆ t.val) (h₂ : t.val \ s.val = {r})
    (hA : A₁.IsGradedBy (J x)) (hB : B₁.IsGradedBy (J y)) :
    Nonempty (WallLevi.{w} A₁ B₁ (splitExtension J) (complexWall (γ r))) := by
  obtain ⟨hr,hr',z,hz,he⟩ := SignChamber.adjacent_face hx hs hy ht' h₁ h₂
  obtain ⟨W,_⟩ := wall_at_face L h hf ha θ hi hθ ht hσ hb hreal hsp ho hst hp hn
    hr hr' hz he hA hB
  exact ⟨W⟩

end Langlands.RealCoveringGroups.StandardIntegral
