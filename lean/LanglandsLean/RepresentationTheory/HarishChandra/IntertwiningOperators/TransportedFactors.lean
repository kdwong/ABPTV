import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneConstruction

/-! # Changes of realization in a parabolic string or a reduced expression -/

noncomputable section

open RootPairing TauCeti Representation
open Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {D : Type*} [Monoid D]

/-- Fixed isomorphisms at the parabolics suffice. Intermediate
identifications cancel even when the scalars vary from step to step.

Blueprint: unitary_shimura.transported_factors
-/
theorem transport_string {I : Type*} {V W : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {π : ∀ i, Representation ℂ D (V i)} {τ : ∀ i, Representation ℂ D (W i)}
    (A : ∀ u v, (π u).IntertwiningMap (π v)) (a : ∀ i, (π i).Equiv (τ i))
    (c : I → I → ℂ) (d : I → ℂ) (P : ℕ → I) (n : ℕ)
    (h₁ : d (P 0) = 1)
    (hc : ∀ i < n, d (P (i+1)) = c (P i) (P (i+1)) * d (P i)) :
    string (fun u v ↦ transport (a u) (a v) (c u v) (A u v)) P n =
      transport (a (P 0)) (a (P n)) (d (P n)) (string A P n) := by
  induction n with
  | zero => rw [string, string, h₁, transport_id]
  | succ i ih =>
    rw [string, string, ih (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)),
      transport_comp, hc i (Nat.lt_succ_self i)]

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Changing by Weyl representatives and multiplying by compatible
normalizing factors preserves the product for every reduced word.

Blueprint: unitary_shimura.transported_factors
-/
theorem transport_word {V W : P.weylGroup → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {π : ∀ i, Representation ℂ D (V i)} {τ : ∀ i, Representation ℂ D (W i)}
    (A : ∀ u v, (π u).IntertwiningMap (π v)) (a : ∀ i, (π i).Equiv (τ i))
    (c : P.weylGroup → P.weylGroup → ℂ) (d : P.weylGroup → ℂ)
    (h₁ : d 1 = 1)
    (hc : ∀ (u : P.weylGroup) (i : b.support), b.IsPos (P.weylGroupToPerm u⁻¹ i) →
      let v := RootPairing.weylGroup.ofIdx P i * u
      d v = c u v * d u)
    (l : List b.support) (hl : (inversions P b (wordProd P b l)).ncard = l.length) :
    word P b (fun u v ↦ transport (a u) (a v) (c u v) (A u v)) l =
      transport (a 1) (a (wordProd P b l)) (d (wordProd P b l)) (word P b A l) := by
  induction l with
  | nil =>
    change IntertwiningMap.id (τ 1) = transport (a 1) (a 1) (d 1) (IntertwiningMap.id (π 1))
    rw [h₁, transport_id]
  | cons i l ih =>
    obtain ⟨ht, hp⟩ := reduced_cons_tail_and_positive P b i l hl
    rw [word, word, ih ht, transport_comp, wordProd_cons]
    exact congrArg (fun z ↦ transport _ _ z _) (hc _ i hp).symm

end Langlands.RealCoveringGroups.StandardIntegral
