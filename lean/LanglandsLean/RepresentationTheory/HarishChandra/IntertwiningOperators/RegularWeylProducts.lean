import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RegularString
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts

/-! # Arbitrary regular choices of the factors of a Weyl product -/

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


attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {K V g : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  {ρ : Representation ℂ K V} {x u : Ω}
  {π : RelativeChamber P J ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (h : IsStandardSystem ρ π (fun i ↦ i.val) u x D)
  (B : ∀ i j, Hom ρ (π i x) ρ (π j x))
  (hb : ∀ i < n, B (Q i) (Q (i+1)) ≠ 0 ∧
    IsRegularAlong u x (π (Q i)) (π (Q (i+1))) (B (Q i) (Q (i+1))))

include h₀ hm hl hw h hb

/-- The product of independently normalized regular factors of a reduced expression.

Blueprint: unitary_shimura.regular_weyl_products
-/
theorem regular_weyl_product :
    string B Q n ≠ 0 ∧ ∃! c : ℂ, c ≠ 0 ∧ string B Q n = c • D (Q 0) (Q n) :=
  regular_string h B Q n (weyl_wall_inclusions h₀ hm hl hw) hb

/-- Equality of images for every regular choice along a relative longest word.

Blueprint: unitary_shimura.regular_weyl_products
-/
theorem regular_long_product [P.IsRootSystem] [P.flip.IsReduced]
    (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))
    (he : ∀ i, i ∈ inversions P b (w n) ↔ b.IsPos i ∧ 0 < P.toLinearMap ξ (P.coroot i)) :
    (Q 0).val = ∅ ∧ (Q n).val = Finset.univ ∧ string B Q n ≠ 0 ∧
    (string B Q n).ker _ _ = (D (Q 0) (Q n)).ker _ _ ∧
    (string B Q n).range _ _ = (D (Q 0) (Q n)).range _ _ := by
  have hi := hw 0 (Nat.zero_le _)
  rw [h₀] at hi
  exact ⟨weyl_initial hi,weyl_opposite hξ (hw n le_rfl) he,
    (regular_weyl_product h₀ hm hl hw h B hb).1,
    regular_string_image h B Q n (weyl_wall_inclusions h₀ hm hl hw) hb⟩

end Langlands.RealCoveringGroups.StandardIntegral
