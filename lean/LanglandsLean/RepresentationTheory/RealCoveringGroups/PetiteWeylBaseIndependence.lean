import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylSign
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-! # Independence of the base in Weyl petiteness -/

noncomputable section

open RootPairing Representation

namespace Langlands.RealCoveringGroups

variable {ι M N V : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℂ V]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

omit [Fintype ι] [FiniteDimensional ℝ M] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private theorem adjacent_weylGroupToPerm_iff (w : P.weylGroup) (i j : ι) :
    AreAdjacentRoots P (P.weylGroupToPerm w i) (P.weylGroupToPerm w j) ↔
      AreAdjacentRoots P i j := by
  let f : P.Aut := w
  let e := RootPairing.Equiv.weightEquiv P P f
  have hr (k : ι) : e (P.root k) = P.root (P.weylGroupToPerm w k) :=
    RootPairing.Hom.root_weightMap_apply P P k f.toHom
  have hv : (e.toLinearMap : M → M) ∘ ![P.root i, P.root j] =
      ![P.root (P.weylGroupToPerm w i), P.root (P.weylGroupToPerm w j)] := by
    funext k
    fin_cases k
    · exact hr i
    · exact hr j
  have hl := e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)
    (v := ![P.root i, P.root j])
  rw [hv] at hl
  have hp : P.pairing (P.weylGroupToPerm w i) (P.weylGroupToPerm w j) = P.pairing i j :=
    f.toHom.pairing i j
  unfold AreAdjacentRoots
  exact and_congr hl (by rw [hp])

set_option backward.isDefEq.respectTransparency false in
/-- The petite Weyl condition is independent of the simple base.

Blueprint: unitary_shimura.petite_weyl_definition
-/
theorem isPetiteWeylRepresentation_base_iff (b b' : P.Base)
    (ρ : Representation ℂ P.weylGroup V) :
    IsPetiteWeylRepresentation P b ρ ↔ IsPetiteWeylRepresentation P b' ρ := by
  classical
  have forward (c d : P.Base) (hc : IsPetiteWeylRepresentation P c ρ) :
      IsPetiteWeylRepresentation P d ρ := by
    obtain ⟨w, hw, _⟩ := c.existsUnique_map_eq d
    have hs (i : ι) : P.weylGroupToPerm w i ∈ d.support ↔ i ∈ c.support := by
      rw [← hw, RootPairing.Base.support_map_eq, RootPairing.weylGroupToPerm_apply]
      exact (w : P.Aut).indexEquiv.injective.mem_finset_image
    refine ⟨?_, hc.2⟩
    intro i hi j hj ha hsign
    obtain ⟨i', rfl⟩ := (P.weylGroupToPerm w).surjective i
    obtain ⟨j', rfl⟩ := (P.weylGroupToPerm w).surjective j
    exact hc.1 i' ((hs i').mp hi) j' ((hs j').mp hj)
      ((adjacent_weylGroupToPerm_iff P w i' j').mp ha)
      ((containsRootPairSign_weylGroupToPerm_iff P ρ w i' j').mp hsign)
  exact ⟨forward b b', forward b' b⟩

end Langlands.RealCoveringGroups
