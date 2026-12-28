import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.ShiftedLeviBound
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetInduction

/-! # The minimal torsion dual of a tempered induction -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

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
  {e : PairEmbedding Q P} {p : Type*} [LieRing p] [LieAlgebra ℂ p]
  {A : Splitting e p} {a : l}


variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  (η : LieCharacter ℂ l) (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ End ℂ E)
  (M : Set l) (Z : Dual ℝ X → l) {χ : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction A.r η τ d P e.i A.j)
local notation "N₊" => ((I).differential '' A.positiveDirections a)
local notation "N₀" => ((I).differential '' (e.b '' M))
local notation "ε" => (compact_evaluation P e.i A.j A.r η τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hξ hx hm


set_option maxHeartbeats 2450000 in
/-- A polynomial estimate on each form in the full minimal torsion dual.

Blueprint: unitary_shimura.tempered_tests
-/
theorem tempered_tests
    (hf : Module.Finite ℂ (E ⧸ power (d '' M) 1))
    (hc : ∀ i j, ⁅Z i,Z j⁆ = 0)
    (hM : ∀ Y ∈ M, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧
      P₀.coroot i ∈ Submodule.span ℝ (P₀.coroot '' J) ∧
      ∀ y : Dual ℝ X, ⁅Z y,Y⁆ = ((c * y (P₀.root i) : ℝ) : ℂ) • Y)
    (ht : HasTemperedExponents P₀ J ρM (fun y ↦ d (Z y)) (d '' M))
    (he : HasBruhatExpansion P₀ b J m ξ ρM x (fun y ↦ d (Z y)) (d '' M)
      ((I).differential (e.b a)) (N₊ ∪ N₀) (LinearMap.ker (ε).toLinearMap))
    (hχ : χ.re = x (restrictedHalfSum P₀ b m) - x ξ) :
    ∀ f ∈ torsion ((I).differential '' (A.positiveDirections a ∪ e.b '' M)),
      ∃ p : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
      ∀ v, ε v = 0 → f (Polynomial.aeval ((I).differential (e.b a)) p v) = 0 := by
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
  rw [Set.image_union]
  have hU : ∀ v ∈ LinearMap.ker (ε).toLinearMap,
      (I).differential (e.b a) v ∈ LinearMap.ker (ε).toLinearMap := by
    intro v hv
    change ε v = 0 at hv
    change ε ((I).differential (e.b a) v) = 0
    rw [← A.jt a, compact_evaluation_lie, hv, map_zero]
  exact fun _ hf ↦ testSpace_filtration hU F s h₀ hs (hF hf)

end Langlands.RealCoveringGroups
