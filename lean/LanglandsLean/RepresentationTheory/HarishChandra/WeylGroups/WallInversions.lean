import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylInclusion

/-! # Inversion sets of single relative wall crossings -/

noncomputable section

open scoped Classical
open RootPairing TauCeti

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set ι} {ξ : X}
  (hξ : IsParabolicallyPositive P b J (P.toLinearMap ξ))

include hξ

/-- An inversion of an admissible representative is outside the inducing Levi.

Blueprint: unitary_shimura.wall_inversions
-/
theorem inverted_at_wall {u : P.weylGroup} {Q : RelativeChamber P J ξ}
    (hu : IsWeylChamber P J ξ b u Q) {i : ι} (hi : i ∈ inversions P b u) :
    0 < P.toLinearMap ξ (P.coroot i) := by
  obtain ⟨hp,hn⟩ := (mem_inversions P b u i).mp hi
  exact lt_of_le_of_ne (hξ.nonneg hp) (fun hz ↦ hn (levi_positive hξ u hu.1 hp hz.symm))

/-- A relative step reverses precisely one full set of proportional restrictions.

Blueprint: unitary_shimura.wall_inversions
-/
theorem wall_inversions {u v : P.weylGroup} {Q T : RelativeChamber P J ξ}
    (hu : IsWeylChamber P J ξ b u Q) (hv : IsWeylChamber P J ξ b (v*u) T)
    (h : Q.val ⊆ T.val) (r : ↥(relativeWalls P J ξ)) (hr : T.val \ Q.val = {r}) :
    inversions P b v = P.weylGroupToPerm u '' {i |
      0 < P.toLinearMap ξ (P.coroot i) ∧ relativeForm P J ξ i = r.val} := by
  rw [inversions_of_nested P b v u ((weyl_inclusion hξ hu hv).mpr h)]
  apply congrArg (Set.image (P.weylGroupToPerm u))
  ext i
  constructor
  · rintro ⟨hi,hn⟩
    have hp := inverted_at_wall hξ hv hi
    have hm : relativeForm P J ξ i ∈ relativeWalls P J ξ :=
      (mem_relativeWalls _ _ _ _).mpr ⟨i,hp,rfl⟩
    have hh : (⟨_,hm⟩ : ↥(relativeWalls P J ξ)) ∈ T.val \ Q.val :=
      Finset.mem_sdiff.mpr ⟨(hv.2 i hp ⟨_,hm⟩ rfl).mpr hi,fun he ↦ hn ((hu.2 i hp ⟨_,hm⟩ rfl).mp he)⟩
    rw [hr,Finset.mem_singleton] at hh
    exact ⟨hp,congrArg Subtype.val hh⟩
  · rintro ⟨hp,he⟩
    have hm : r ∈ T.val \ Q.val := by rw [hr]; exact Finset.mem_singleton_self _
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hm
    exact ⟨(hv.2 i hp r he).mp h₁,fun hi ↦ h₂ ((hu.2 i hp r he).mpr hi)⟩

end Langlands.RealCoveringGroups.StandardIntegral
