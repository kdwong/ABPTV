import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPullback
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicStrings
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFactorization

/-! # Nonvanishing along parabolic strings and reduced expressions -/

noncomputable section

open RootPairing TauCeti Representation Langlands.HarishChandra.Jacquet

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D : Type*} [Monoid D] {N : Set D} {a : D} {χ : ℂ}

section Parabolics

variable {I : Type*} {V : I → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}
  (A : ∀ u v, (π u).IntertwiningMap (π v)) (P : ℕ → I) (n : ℕ)
  (ha : ∀ i < n, Set.InjOn (A (P i) (P (i+1))).toLinearMap.dualMap
    (eigenforms (π (P (i+1))) N a χ : Set _))

include ha

/-- Propagation of eigenforms along a parabolic string.

Blueprint: unitary_shimura.eigenform_products
-/
theorem string_injective : Set.InjOn (string A P n).toLinearMap.dualMap
    (eigenforms (π (P n)) N a χ : Set _) := by
  induction n with
  | zero => exact fun _ _ _ _ h ↦ h
  | succ n ih =>
    rw [string]
    exact pullback_comp _ _ (ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) (ha n (Nat.lt_succ_self n))

/-- Detection at the final parabolic.

Blueprint: unitary_shimura.eigenform_products
-/
theorem string_ne_zero (h : eigenforms (π (P n)) N a χ ≠ ⊥) : string A P n ≠ 0 :=
  ne_zero_of_pullback _ (string_injective A P n ha) h

end Parabolics

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
  {V : P.weylGroup → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
  {π : ∀ w, Representation ℂ D (V w)}
  (A : ∀ u v, (π u).IntertwiningMap (π v))
  (ha : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
    let v := RootPairing.weylGroup.ofIdx P i * u
    Set.InjOn (A u v).toLinearMap.dualMap (eigenforms (π v) N a χ : Set _))
  (l : List b.support)
  (hl : (inversions P b (wordProd P b l)).ncard = l.length)

include ha hl

/-- Every factor in a reduced expression is a simple left ascent.

Blueprint: unitary_shimura.eigenform_products
-/
theorem word_injective : Set.InjOn (word P b A l).toLinearMap.dualMap
    (eigenforms (π (wordProd P b l)) N a χ : Set _) := by
  induction l with
  | nil => exact fun _ _ _ _ h ↦ h
  | cons i l ih =>
    obtain ⟨ht,hp⟩ := reduced_cons_tail_and_positive P b i l hl
    rw [word, wordProd_cons]
    exact pullback_comp _ _ (ih ht) (ha _ i hp)

/-- Detection for a reduced Weyl product.

Blueprint: unitary_shimura.eigenform_products
-/
theorem word_ne_zero (h : eigenforms (π (wordProd P b l)) N a χ ≠ ⊥) : word P b A l ≠ 0 :=
  ne_zero_of_pullback _ (word_injective P b A ha l hl) h

end Langlands.RealCoveringGroups.StandardIntegral
