import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.ShiftedLeviBound
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetOrdinary

/-! # From the tempered criterion on the Levi to the ordinary grading bound -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {J : Set ι} [Fintype J] {ξ ρM : X} {x : Dual ℝ X} {m : ι → ℝ}
  (hξ : IsParabolicallyPositive P₀ b J (P₀.toLinearMap ξ))
  (hx : IsParabolicallyPositive P₀.flip b.flip J x)
  (hm : ∀ (v : P₀.weylGroup) i, m (P₀.weylGroupToPerm v i) = m i)

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  (h : IsGKModule P ρ σ) (d : l →ₗ⁅ℂ⁆ End ℂ E)
  (M : Set l) (Z : Dual ℝ X → l) {χ : ℂ} {U : Submodule ℂ V}

set_option quotPrecheck false
local notation "D" => (A.coinvariants h)
local notation "N₊" => (σ '' A.positiveDirections a)
local notation "N₀" => (σ '' (e.b '' M))

include hξ hx hm

set_option maxHeartbeats 1550000 in
/-- The only exponent criterion on the inducing space concerns
simultaneous ordinary weights for the minimal Levi nilradical.

Blueprint: unitary_shimura.tempered_restriction
-/
theorem tempered_restriction (ho : Opposite A B a)
    (had : IsHarishChandraModule Q (D).compact (D).differential)
    (hsep : ∀ v, (∀ k, v ∈ power N₊ 1 ⊔ power N₀ k) → v ∈ power N₊ 1)
    (hU : ∀ v ∈ U, σ (e.b a) v ∈ U)
    (hf : Module.Finite ℂ (E ⧸ power (d '' M) 1))
    (hc : ∀ i j, ⁅Z i,Z j⁆ = 0)
    (hM : ∀ Y ∈ M, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' J) ∧
      ∀ y : Dual ℝ X, ⁅Z y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht : HasTemperedExponents P₀ J ρM (fun y ↦ d (Z y)) (d '' M))
    (he : HasBruhatExpansion P₀ b J m ξ ρM x (fun y ↦ d (Z y)) (d '' M)
      (σ (e.b a)) (N₊ ∪ N₀) U)
    (hχ : χ.re = x (restrictedHalfSum P₀ b m) - x ξ) :
    ExcludesRay (σ (e.b a)) N₊ χ U := by
  have := Q.finite
  have hle : Submodule.span ℂ (d '' M) ≤ LinearMap.range d.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,_,rfl⟩
    exact ⟨Y,rfl⟩
  have : Module.Finite ℂ (Submodule.span ℂ (d '' M)) :=
    Submodule.finiteDimensional_of_le hle
  have h₁ (i j v) : d (Z i) (d (Z j) v) = d (Z j) (d (Z i) v) := by
    have hh := d.map_lie (Z i) (Z j)
    rw [hc,map_zero] at hh
    exact sub_eq_zero.mp (LinearMap.congr_fun hh.symm v)
  have h₂ : ∀ W ∈ d '' M, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' J) ∧
      ∀ y : Dual ℝ X, ∀ v, d (Z y) (W v) - W (d (Z y) v) =
        ((c * y (P₀.root i) : ℝ) : ℂ) • W v := by
    rintro _ ⟨Y,hy,rfl⟩
    obtain ⟨i,c,hn,hi,hj,hY⟩ := hM Y hy
    refine ⟨i,c,hn,hi,hj,fun y v ↦ ?_⟩
    have hh := d.map_lie (Z y) Y
    rw [hY,map_smul] at hh
    exact LinearMap.congr_fun hh.symm v
  obtain ⟨F,s,hF,h₀,hs⟩ := he.weights hξ hx hm ht h₁ h₂ hχ
  exact ho.excludesRay h M had hsep hU F s hF h₀ hs

end Langlands.RealCoveringGroups
