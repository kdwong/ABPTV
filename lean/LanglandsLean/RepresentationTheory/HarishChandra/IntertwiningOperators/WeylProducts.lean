import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OppositeChambers
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicBlocks
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransportedFactors

/-! # Weyl products on the canonical chamber arrangement -/

noncomputable section

open RootPairing TauCeti Representation
open Langlands.HarishChandra

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {J : Set ι} {ξ : X}
  {Q : ℕ → RelativeChamber P J ξ}
  {w v : ℕ → P.weylGroup} {n : ℕ}
  (h₀ : w 0 = 1) (hm : ∀ i < n, w (i+1) = v i * w i)
  (hl : (inversions P b (w n)).ncard =
    ∑ i ∈ Finset.range n, (inversions P b (v i)).ncard)
  (hw : ∀ i ≤ n, IsWeylChamber P J ξ b (w i) (Q i))

include h₀ hm hl hw

/-- Length additivity gives inclusion of the relative separating walls.

Blueprint: unitary_shimura.weyl_products
-/
theorem weyl_wall_inclusions : ∀ i < n, (Q i).val ⊆ (Q (i+1)).val := by
  intro i hi t ht
  obtain ⟨j,hj,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
  exact ((hw _ hi).2 j hj t he).mpr (block_inversions P b w v h₀ n hm hl i hi
    (((hw _ hi.le).2 j hj t he).mp ht))

variable {D : Type*} [Monoid D] {V : RelativeChamber P J ξ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {π : ∀ i, Representation ℂ D (V i)}
  (A : ∀ i j, (π i).IntertwiningMap (π j))
  (h₁ : ∀ i, A i i = IntertwiningMap.id _)
  (h : ∀ i j k : RelativeChamber P J ξ, i.val ⊆ j.val → j.val ⊆ k.val → A i k = (A j k).comp (A i j))

include h₁ h

/-- Factorization along arbitrary admissible blocks, on the canonical
relative arrangement of the parameter.

Blueprint: unitary_shimura.weyl_products
-/
theorem weyl_product : A (Q 0) (Q n) = string A Q n :=
  increasing_string A Subtype.val h₁ h Q n (weyl_wall_inclusions h₀ hm hl hw)

/-- Transport through isomorphisms of the inducing realizations,
with compatible scalar normalizations.

Blueprint: unitary_shimura.weyl_products
-/
theorem transported_weyl_product {W : RelativeChamber P J ξ → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {τ : ∀ i, Representation ℂ D (W i)} (a : ∀ i, (π i).Equiv (τ i))
    (c : RelativeChamber P J ξ → RelativeChamber P J ξ → ℂ)
    (d : RelativeChamber P J ξ → ℂ)
    (hd : d (Q 0) = 1)
    (hc : ∀ i < n, d (Q (i+1)) = c (Q i) (Q (i+1)) * d (Q i)) :
    transport (a (Q 0)) (a (Q n)) (d (Q n)) (A (Q 0) (Q n)) =
      string (fun i j ↦ transport (a i) (a j) (c i j) (A i j)) Q n := by
  rw [transport_string A a c d Q n hd hc,← weyl_product h₀ hm hl hw A h₁ h]

/-- When the product ends at the relative longest element the
operator is the one between the two extreme chambers.

Blueprint: unitary_shimura.weyl_products
-/
theorem relative_long_product [P.IsRootSystem] [P.flip.IsReduced]
    (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    (he : ∀ i, i ∈ inversions P b (w n) ↔ b.IsPos i ∧ 0 < P.toLinearMap ξ (P.coroot i)) :
    (Q 0).val = ∅ ∧ (Q n).val = Finset.univ ∧ A (Q 0) (Q n) = string A Q n := by
  have hi := hw 0 (Nat.zero_le _)
  rw [h₀] at hi
  exact ⟨weyl_initial hi,weyl_opposite hξ (hw n le_rfl) he,weyl_product h₀ hm hl hw A h₁ h⟩

end Langlands.RealCoveringGroups.StandardIntegral
