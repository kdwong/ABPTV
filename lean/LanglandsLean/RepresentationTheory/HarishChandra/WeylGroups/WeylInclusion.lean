import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.NestedInversions
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts

/-! # The order on relative chambers and length additivity -/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set ι} {ξ : X}
  (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))

include hξ

/-- The full inversion sets are nested precisely when the relative
wall sets are nested. No choice of a root for each wall is required.

Blueprint: unitary_shimura.weyl_inclusion
-/
theorem weyl_inclusion {w v : P.weylGroup} {Q T : RelativeChamber P J ξ}
    (hw : IsWeylChamber P J ξ b w Q) (hv : IsWeylChamber P J ξ b v T) :
    inversions P b w ⊆ inversions P b v ↔ Q.val ⊆ T.val := by
  constructor
  · intro h t ht
    obtain ⟨i,hi,he⟩ := (mem_relativeWalls _ _ _ _).mp t.property
    exact (hv.2 i hi t he).mpr (h ((hw.2 i hi t he).mp ht))
  · intro h i hi
    obtain ⟨hp,hn⟩ := (mem_inversions P b w i).mp hi
    rcases (hξ.nonneg hp).eq_or_lt with hz | ht
    · exact (hn (levi_positive hξ w hw.1 hp hz.symm)).elim
    have hm : relativeForm P J ξ i ∈ relativeWalls P J ξ :=
      (mem_relativeWalls _ _ _ _).mpr ⟨i,ht,rfl⟩
    exact (hv.2 i ht ⟨_,hm⟩ rfl).mp (h ((hw.2 i ht ⟨_,hm⟩ rfl).mpr hi))

/-- Exact equivalence, with arbitrarily large admissible factors.

Blueprint: unitary_shimura.weyl_inclusion
-/
theorem weyl_length_iff {Q : ℕ → RelativeChamber P J ξ}
    {w v : ℕ → P.weylGroup} {n : ℕ}
    (h₀ : w 0 = 1) (hm : ∀ i < n, w (i+1) = v i * w i)
    (hw : ∀ i ≤ n, IsWeylChamber P J ξ b (w i) (Q i)) :
    (inversions P b (w n)).ncard = ∑ i ∈ Finset.range n, (inversions P b (v i)).ncard ↔
    ∀ i < n, (Q i).val ⊆ (Q (i+1)).val := by
  exact ⟨fun h ↦ weyl_wall_inclusions h₀ hm h hw,fun h ↦ block_length_of_nested P b w v h₀ n hm
    (fun i hi ↦ (weyl_inclusion hξ (hw i hi.le) (hw (i+1) hi)).mpr (h i hi))⟩

end Langlands.RealCoveringGroups.StandardIntegral
