import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularParabolic
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeChambers

/-! # Graded parabolics on an entire arrangement -/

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

set_option maxHeartbeats 1000000 in
/-- The graph of the projection depends only on the chamber of the parameter.

Blueprint: unitary_shimura.sign_gradings
-/
theorem grading_in_chamber (h : HasRelativeWeights D₀ γ)
    (hx : ∀ i, γ i x ≠ 0) (hy : ∀ i, γ i y ≠ 0)
    (he : ∀ i, γ i x < 0 ↔ γ i y < 0) (hA : A.IsGradedBy (J x)) :
    A.IsGradedBy (J y) := by
  have hs (i) : 0 < γ i x * γ i y := by
    by_cases ht : γ i x < 0
    · exact mul_pos_of_neg_of_neg ht ((he i).mp ht)
    exact mul_pos (lt_of_le_of_ne (not_lt.mp ht) (hx i).symm)
      (lt_of_le_of_ne (not_lt.mp ((he i).not.mp ht)) (hy i).symm)
  have hh : positivePart (e₀.b (J x)) = positivePart (e₀.b (J y)) := h.positive_eq hs
  intro X Y
  rw [hA,hh]

set_option maxHeartbeats 1350000 in
/-- One opposite pair suffices for the existence of splittings at all chambers.

Blueprint: unitary_shimura.sign_gradings
-/
theorem exists_chamber_splittings (h : HasRelativeWeights D₀ γ)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (ho : Opposite A B (J o)) (hp : ∀ i, γ i o ≠ 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v)) :
    ∃ (S : SignChamber γ → LieSubalgebra ℂ g) (U : ∀ i, Splitting e₀ (S i)),
      ∀ s : SignChamber γ, ∃ x, (∀ i, γ i x ≠ 0) ∧ (∀ i, i ∈ s.val ↔ γ i x < 0) ∧
        (U s).IsGradedBy (J x) := by
  have he (s : SignChamber γ) : ∃ S : LieSubalgebra ℂ g, ∃ U : Splitting e₀ S,
      ∃ x, (∀ i, γ i x ≠ 0) ∧ (∀ i, i ∈ s.val ↔ γ i x < 0) ∧ U.IsGradedBy (J x) := by
    obtain ⟨x,hx,hs⟩ := s.exists_point
    obtain ⟨S,_,U,_,hU,_⟩ :=
      h.regular_parabolic (fun _ ↦ rfl) hf ha θ hi hθ ht ho hp hx
    exact ⟨S,U,x,hx,hs,hU⟩
  choose S U hU using he
  exact ⟨S,U,hU⟩

set_option maxHeartbeats 1800000 in
/-- Parabolics of opposite sign chambers are opposite for every coherent choice of splittings.

Blueprint: unitary_shimura.sign_gradings
-/
theorem chamber_opposition [Fintype I] (h : HasRelativeWeights D₀ γ)
    (hf : ∀ v k, M.adjoint k (J v) = J v) (ha : ∀ v (Z : m), ⁅J v,Z⁆ = 0)
    (ho : Opposite A B (J o))
    {p₁ : SignChamber γ → Type*} [∀ i, LieRing (p₁ i)] [∀ i, LieAlgebra ℂ (p₁ i)]
    (U : ∀ i, Splitting e₀ (p₁ i))
    (hg : ∀ s : SignChamber γ, ∃ x, (∀ i, γ i x ≠ 0) ∧ (∀ i, i ∈ s.val ↔ γ i x < 0) ∧
      (U s).IsGradedBy (J x)) :
    ∀ i, ∃ j c, Opposite (U i) (U j) c := by
  intro s
  obtain ⟨x,hx,_,hA⟩ := hg s
  have hneg (i) : γ i (-x) ≠ 0 := by rw [map_neg];exact neg_ne_zero.mpr (hx i)
  obtain ⟨t,ht⟩ := SignChamber.of_regular _ hneg
  obtain ⟨y,hy,ht',hB⟩ := hg t
  have hB' := grading_in_chamber h hy hneg (fun i ↦ (ht' i).symm.trans (ht i)) hB
  rw [map_neg] at hB'
  refine ⟨t,J x,graded_opposition (hf x) (ha x) ?_ (h.real_spectrum x) hA hB'⟩
  intro Y hY
  have h₀ : ⁅e₀.b (J o),Y⁆ = 0 :=
    h.centralizes (x := x) (y := o) (fun i hi ↦ False.elim (hx i hi)) hY
  obtain ⟨Z,hZ⟩ := (ho.centralizer _).mp h₀
  exact ⟨Z,hZ.symm⟩

end Langlands.RealCoveringGroups.StandardIntegral
