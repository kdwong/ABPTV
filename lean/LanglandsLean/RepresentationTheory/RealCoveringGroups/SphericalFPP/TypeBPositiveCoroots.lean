import LanglandsLean.AlgebraicGroups.RootData.PositiveBaseSupport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBCoroots

/-! # Type-B coroots for the prescribed positive system -/

noncomputable section

open RootPairing Module

namespace Langlands.RealCoveringGroups

/-- The simple-coroot pairings for a prescribed type-B positive base
are the adjacent coordinate differences and twice the final coordinate. -/
theorem exists_typeB_simple_coroot_pairings_for_positive_base
    {ι X Y : Type*} [Finite ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
    {r : ℕ} (e : Basis (Fin (r + 1)) ℝ X)
    (he : Set.range P.root = Langlands.RootData.rootSetB e)
    (b : P.Base) (f : Dual ℝ X)
    (hpos : ∀ i, b.IsPos i ↔ 0 < f (P.root i))
    (hchain : ∀ i : Fin r, f (e i.succ) < f (e i.castSucc))
    (hlast : 0 < f (e (Fin.last r))) :
    ∃ s : b.support ≃ Fin (r + 1),
      (∀ i : Fin r, P.root (s.symm i.castSucc) = e i.castSucc - e i.succ) ∧
      P.root (s.symm (Fin.last r)) = e (Fin.last r) ∧
      (∀ (q : X) (i : Fin r), P.toLinearMap q (P.coroot (s.symm i.castSucc)) =
        e.equivFun q i.castSucc - e.equivFun q i.succ) ∧
      ∀ q : X, P.toLinearMap q (P.coroot (s.symm (Fin.last r))) =
        2 * e.equivFun q (Fin.last r) := by
  obtain ⟨c, s, hcchain, hclast, hpairchain, hpairlast⟩ :=
    exists_typeB_simple_coroot_pairings P e he
  have hsimple (i : c.support) : b.IsPos i := by
    apply (hpos i).mpr
    rw [← s.symm_apply_apply i]
    refine Fin.lastCases ?_ (fun j ↦ ?_) (s i)
    · rw [hclast]
      exact hlast
    · rw [hcchain, map_sub]
      exact sub_pos.mpr (hchain j)
  have hsupport := Langlands.RootData.rootBase_support_eq_of_simple_isPos P c b
    (fun i hi ↦ hsimple ⟨i, hi⟩)
  rw [← hsupport]
  exact ⟨s, hcchain, hclast, hpairchain, hpairlast⟩

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_typeB_simple_coroot_pairings_for_positive_base
