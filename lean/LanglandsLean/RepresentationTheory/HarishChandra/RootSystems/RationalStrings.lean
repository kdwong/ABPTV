import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RationalCocycle
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RegularInverse

/-! # Unrestricted composition on a common rational domain -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {x : Ω} {S : Set Ω}
  {A : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)}
  (h : IsRationalCocycle σ S A)

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ Ω ↦ (a : Ω → ℂ)))

include h

/-- The identity of rational families holds for every string.

Blueprint: unitary_shimura.rational_strings
-/
theorem rational_string (P : ℕ → I) (n : ℕ) {z : Ω} (hz : z ∈ S) :
    A (P 0) (P n) z = string (fun i j ↦ A i j z) P n := by
  induction n with
  | zero => exact h.identity _ z hz
  | succ n ih =>
    rw [string,h.comp (P 0) (P n) (P (n+1)) z hz,ih]

variable {G : ComplexAffineGroup K} (hG : G.IsReductive)
  (hr : ∀ i, G.IsRational (ρ i)) (ha : ∀ i, G.FiniteMultiplicities (ρ i))

include hG hr ha

/-- Whenever every factor has a regular value the entire product
does as well, with the asserted value.

Blueprint: unitary_shimura.rational_strings
-/
theorem value_string (T : ∀ i j, (ρ i).IntertwiningMap (ρ j)) (P : ℕ → I) (n : ℕ)
    (ht : ∀ i < n, HasOperatorValue R S x (A (P i) (P (i+1))) (T (P i) (P (i+1)))) :
    HasOperatorValue R S x (A (P 0) (P n)) (string T P n) := by
  induction n with
  | zero =>
    rw [string]
    exact HasOperatorValue.identity.congr fun z hz v ↦ DFunLike.congr_fun (h.identity _ z hz).symm v
  | succ n ih =>
    rw [string]
    apply ((ht n (Nat.lt_succ_self _)).comp (ih (fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)))
      hG (hr _) (ha _)).congr
    exact fun z hz v ↦ DFunLike.congr_fun (h.comp _ (P n) _ z hz).symm v

/-- The exact obstruction to specializing the reverse step.

Blueprint: unitary_shimura.rational_strings
-/
theorem reverse_value (hs : ∀ f ∈ R, (∀ z ∈ S, f z = 0) → f x = 0) {i j : I}
    {T : (ρ i).IntertwiningMap (ρ j)} (ht : HasOperatorValue R S x (A i j) T) :
    (∃ U, HasOperatorValue R S x (A j i) U) ↔ Function.Bijective T := by
  refine ht.inverse_iff hG (hr i) (hr j) (ha i) (ha j) hs ?_ ?_
  · exact fun z hz v ↦ DFunLike.congr_fun ((h.comp i j i z hz).symm.trans (h.identity i z hz)) v
  · exact fun z hz v ↦ DFunLike.congr_fun ((h.comp j i j z hz).symm.trans (h.identity j z hz)) v

end Langlands.RealCoveringGroups.StandardIntegral
