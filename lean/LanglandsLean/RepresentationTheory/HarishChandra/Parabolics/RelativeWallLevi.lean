import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviInverse
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviParabolics
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedNontrivial
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RealWallDirection
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.FixedComplexWall

/-! # Oriented wall data from the centralizer of a relative hyperplane -/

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
  {A : Splitting e₀ p} {B : Splitting e₀ q} {o u : V}
  {p₁ q₁ : Type*} [LieRing p₁] [LieAlgebra ℂ p₁] [LieRing q₁] [LieAlgebra ℂ q₁]
  {A₁ : Splitting e₀ p₁} {B₁ : Splitting e₀ q₁} {x y : V}
variable {I : Type*} {γ : I → Dual ℝ V} {r : I} {z : V}
  (L : RelativeLevi.{w} e₀ J (γ r))

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

set_option quotPrecheck false
local notation "D₀" => ((e₀.b.toLinearMap.restrictScalars ℝ).comp J)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3800000 in
/-- The outer and two inner parabolics, inverse images, and geometric rank-one data.

Blueprint: unitary_shimura.relative_wall_levi
-/
theorem relative_wall_levi_image
    (h : HasRelativeWeights D₀ γ)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    (ho : Opposite A B (J o))
    (hst : ∀ k, P.adjoint k (e₀.b (J o)) = e₀.b (J o) → ∃ h, k = e₀.i h)
    (hp : γ r o = 1) (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X)
    (hs : ∀ X : m, ∃ Y ∈ derivedSeries ℂ m 1, ∃ Z v, X = Y + M.embedding Z + splitExtension J v)
    (hu : γ r u = 1) (hd : L.n.b (J u) ∈ derivedSeries ℂ L.l 1)
    (hx : 0 < γ r x) (hy : γ r y < 0) (hz : γ r z = 0)
    (he : ∀ i, i ≠ r → 0 < γ i x * γ i z ∧ 0 < γ i y * γ i z)
    (hA : A₁.IsGradedBy (J x)) (hB : B₁.IsGradedBy (J y)) :
    ∃ W : WallLevi.{w} A₁ B₁ (splitExtension J) (complexWall (γ r)),
      Set.range W.e.i = Set.range L.j.i := by
  have hc (i) (hi' : γ i z = 0) : i = r := by
    by_contra hne
    have hb := (he i hne).1
    rw [hi',mul_zero] at hb
    exact (lt_irrefl 0) hb
  have hr : γ r u ≠ 0 := hu.trans_ne one_ne_zero
  obtain ⟨φ,hφ,_,hK,hv⟩ := L.involution h hz hc θ hi hθ ht
  obtain ⟨S,U,hU⟩ := L.outer h hz hc θ hi hθ ht
  obtain ⟨T,T',W,W',hW,hW',hw⟩ :=
    L.inner h hz hc hf ha φ hφ hK hv (hp.trans_ne one_ne_zero) hr ho
  have h₁ := L.inverse h hz (fun i hi ↦ (he i hi).1)
    (show 0 < γ r x * γ r u by rw [hu,mul_one];exact hx) hA hU hW
  have hW'' : W'.IsGradedBy (J (-u)) := by rw [map_neg];exact hW'
  have h₂ := L.inverse h hz (fun i hi ↦ (he i hi).2)
    (show 0 < γ r y * γ r (-u) by
      rw [map_neg,hu,mul_neg,mul_one];exact neg_pos.mpr hy) hB hU hW''
  have hk (Z) : φ (L.Q.embedding Z) = L.Q.embedding Z := (hK _).mpr ⟨Z,rfl⟩
  have hn' := hW.nontrivial ((L.one_line h hz hc).real_spectrum u) φ (hv u) (L.noncentral hr hn)
  have hg : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ t : ℝ,
      ⁅L.j.b (L.n.b (J u)),Y⁆ = (t : ℂ) • Y} := by
    rw [← L.inclusion]
    exact h.real_spectrum u
  obtain ⟨d,hd'⟩ := real_wall_direction hu L.kernel φ hk hv hs hd hw hn' hg
  refine ⟨{
    H := L.H
    l := L.l
    Q := L.Q
    e := L.j
    n := L.n
    a := S
    A := U
    b := T
    b' := T'
    B := W
    B' := W'
    inclusion := L.inclusion
    source := h₁
    target := h₂
    W := d
    opposite := hd'.symm ▸ hw
    stabilizer := ?_
    fixed := by rw [hd'];exact fixed_complex_wall L hu
    cartan := cartan_components φ hφ hK
  },rfl⟩
  rw [hd']
  exact L.stabilizer (hp.trans hu.symm) hst

set_option maxHeartbeats 3800000 in
/-- Existence of the induced wall data for the two given splittings.

Blueprint: unitary_shimura.relative_wall_levi
-/
theorem relative_wall_levi
    (h : HasRelativeWeights D₀ γ)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    (ho : Opposite A B (J o))
    (hst : ∀ k, P.adjoint k (e₀.b (J o)) = e₀.b (J o) → ∃ h, k = e₀.i h)
    (hp : γ r o = 1) (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X)
    (hs : ∀ X : m, ∃ Y ∈ derivedSeries ℂ m 1, ∃ Z v, X = Y + M.embedding Z + splitExtension J v)
    (hu : γ r u = 1) (hd : L.n.b (J u) ∈ derivedSeries ℂ L.l 1)
    (hx : 0 < γ r x) (hy : γ r y < 0) (hz : γ r z = 0)
    (he : ∀ i, i ≠ r → 0 < γ i x * γ i z ∧ 0 < γ i y * γ i z)
    (hA : A₁.IsGradedBy (J x)) (hB : B₁.IsGradedBy (J y)) :
    Nonempty (WallLevi.{w} A₁ B₁ (splitExtension J) (complexWall (γ r))) := by
  obtain ⟨W,_⟩ := relative_wall_levi_image L h hf ha θ hi hθ ht ho hst hp hn hs hu hd
    hx hy hz he hA hB
  exact ⟨W⟩

end Langlands.RealCoveringGroups.StandardIntegral
