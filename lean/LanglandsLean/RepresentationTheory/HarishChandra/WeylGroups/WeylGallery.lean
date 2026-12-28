import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WallInversions
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalGalleries

/-! # Admissible products with a single relative wall at each step -/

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

set_option maxHeartbeats 1800000 in
/-- A minimal gallery to any relative chamber yields an admissible product.
Each block reverses the roots at precisely one relative wall.

Blueprint: unitary_shimura.weyl_gallery
-/
theorem weyl_gallery (s t : RelativeChamber P J ξ) (hs : s.val = ∅) :
    let n := t.val.card
    ∃ (Q : ℕ → RelativeChamber P J ξ) (u v : ℕ → P.weylGroup),
      Q 0 = s ∧ Q n = t ∧ (∀ j, IsWeylChamber P J ξ b (u j) (Q j)) ∧
      u 0 = 1 ∧ (∀ j < n, u (j+1) = v j * u j) ∧
      (inversions P b (u n)).ncard = (∑ j ∈ Finset.range n, (inversions P b (v j)).ncard) ∧
      ∀ j < n, (Q j).val ⊆ (Q (j+1)).val ∧
        ∃ r : ↥(relativeWalls P J ξ), (Q (j+1)).val \ (Q j).val = {r} ∧
          inversions P b (v j) = P.weylGroupToPerm (u j) '' {i |
            0 < P.toLinearMap ξ (P.coroot i) ∧ relativeForm P J ξ i = r.val} := by
  intro n
  have hx := (mem_leviSpace P J ξ).mpr hξ.2.1
  obtain ⟨Q,h₀,ht,hQ⟩ := minimal_gallery
    (fun i : ↥(relativeWalls P J ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hx⟩ (relative_wall_one P J ξ hx) (fun i : RelativeChamber P J ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular s hs t
  choose u hu using fun j ↦ weyl_of_chamber hξ (Q j)
  let v := fun j ↦ u (j+1) * (u j)⁻¹
  have hm (j) : u (j+1) = v j * u j := (inv_mul_cancel_right _ _).symm
  obtain ⟨T,hT⟩ := weyl_signs hξ 1 (by
    intro i hi
    simpa using (show i ∈ b.support from hξ.1 hi))
  have hs' : T = Q 0 := Subtype.ext ((weyl_initial hT).trans (by rw [h₀,hs]))
  have hu₀ : u 0 = 1 := weyl_unique hξ (hu 0) (hs' ▸ hT)
  refine ⟨Q,u,v,h₀,ht,hu,hu₀,fun j _ ↦ hm j,?_,?_⟩
  · exact (weyl_length_iff hξ hu₀ (fun j _ ↦ hm j) (fun j _ ↦ hu j)).mpr
      (fun j hj ↦ (hQ j hj).1)
  intro j hj
  obtain ⟨hl,hr⟩ := hQ j hj
  obtain ⟨r,he⟩ := Finset.card_eq_one.mp hr
  refine ⟨hl,r,he,wall_inversions hξ (hu j) ?_ hl r he⟩
  rw [← hm]
  exact hu _

/-- Every admissible representative of the opposite chamber is the relative
longest element, expressed as a product of the two longest elements.

Blueprint: unitary_shimura.weyl_gallery
-/
theorem weyl_longest_at_end {t : RelativeChamber P J ξ} {u : P.weylGroup}
    (ht : t.val = Finset.univ) (hu : IsWeylChamber P J ξ b u t) :
    ∃ g l : P.weylGroup,
      (∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm g i)) ∧
      l ∈ MulAction.stabilizer P.weylGroup ξ ∧
      (∀ v ∈ MulAction.stabilizer P.weylGroup ξ,
        (inversions P b v).ncard ≤ (inversions P b l).ncard) ∧ u = g*l := by
  obtain ⟨g,l,hg,hl,hm,hi,ha⟩ := long_admissible hξ
  obtain ⟨Q,hQ⟩ := weyl_signs hξ (g*l) ha
  have he : Q = t := Subtype.ext ((weyl_opposite hξ hQ hi).trans ht.symm)
  exact ⟨g,l,hg,hl,hm,weyl_unique hξ hu (he ▸ hQ)⟩

end Langlands.RealCoveringGroups.StandardIntegral
