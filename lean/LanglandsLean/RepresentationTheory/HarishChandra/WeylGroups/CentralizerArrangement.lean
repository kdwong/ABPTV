import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SignGradings
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WallFromCentralizer

/-! # All parabolics and inverse images from one unoriented Levi pair per wall -/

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
  {A : Splitting e₀ p} {B : Splitting e₀ q} {o x y : V}
  {I : Type*} {γ : I → Dual ℝ V}

set_option quotPrecheck false
local notation "D₀" => ((e₀.b.toLinearMap.restrictScalars ℝ).comp J)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype I]

set_option maxHeartbeats 4250000 in
/-- Opposite chamber pairs, including the given endpoints, and the two inverse images
at every adjacent crossing.

Blueprint: unitary_shimura.centralizer_arrangement
-/
theorem centralizer_arrangement [DecidableEq I] [HasCentralRadical ℂ m]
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
    (hp : ∀ r, γ r o = 1) (hn : ∀ r, ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X)
    (hL : ∀ r, Nonempty (RelativeLevi.{w} e₀ J (γ r)))
    {s t : SignChamber γ} (hs : s.val = ∅) (ht' : t.val = Finset.univ) :
    ∃ (S : SignChamber γ → LieSubalgebra ℂ g) (U : ∀ i, Splitting e₀ (S i)),
      (∀ i : SignChamber γ, ∀ v, (∀ r, γ r v ≠ 0) → (∀ r, r ∈ i.val ↔ γ r v < 0) →
        (U i).IsGradedBy (J v)) ∧
      Opposite (U s) (U t) (J o) ∧ (∀ i, ∃ j c, Opposite (U i) (U j) c) ∧
      ∀ (i j : SignChamber γ) r, i.val ⊆ j.val → j.val \ i.val = {r} →
        Nonempty (WallLevi.{w} (U i) (U j) (splitExtension J) (complexWall (γ r))) := by
  have hp' (i) : γ i o ≠ 0 := (hp i).trans_ne one_ne_zero
  obtain ⟨S,U,hU⟩ := exists_chamber_splittings h hf ha ho hp' θ hi hθ ht
  have hg (i : SignChamber γ) (v : V) (hv : ∀ r, γ r v ≠ 0)
      (he : ∀ r, r ∈ i.val ↔ γ r v < 0) : (U i).IsGradedBy (J v) := by
    obtain ⟨x,hx,h₀,h₁⟩ := hU i
    exact grading_in_chamber h hx hv (fun r ↦ (h₀ r).symm.trans (he r)) h₁
  refine ⟨S,U,hg,?_,chamber_opposition h hf ha ho U hU,?_⟩
  · have hu := hg s o hp' (fun i ↦ by simp [hs,hp])
    have hv := hg t (-o) (fun i ↦ by simp [hp]) (fun i ↦ by simp [ht',hp])
    rw [map_neg] at hv
    refine graded_opposition (hf o) (ha o) ?_ (h.real_spectrum o) hu hv
    intro X hX
    obtain ⟨Y,hY⟩ := (ho.centralizer X).mp hX
    exact ⟨Y,hY.symm⟩
  intro i j r hij he
  obtain ⟨x,hx,he₁,hA⟩ := hU i
  obtain ⟨y,hy,he₂,hB⟩ := hU j
  obtain ⟨L⟩ := hL r
  exact wall_from_centralizer L h hf ha θ hi hθ ht hσ hb hreal hsp ho hst (hp r) (hn r)
    hx he₁ hy he₂ hij he hA hB

end Langlands.RealCoveringGroups.StandardIntegral
