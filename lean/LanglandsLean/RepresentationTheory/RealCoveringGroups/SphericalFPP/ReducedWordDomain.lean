import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coroots
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReducedFactors
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.LeviLongest

/-! # The ordinary domain of all reduced-word factors

At a real dominant parameter every factor of a reduced expression,
including a length-additive factorization, has a nonnegative real
coroot argument. Thus no value of an original intertwiner at a pole
is used in the proof. This belongs to the final hypothesis review.
-/

noncomputable section

open RootPairing TauCeti

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

omit [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] in
/-- Appending a word transforms the earlier coroot indices by the
inverse of the appended Weyl product. -/
theorem reducedWeylFactors_append (l r : List b.support) :
    reducedWeylFactors P b (l ++ r) =
      ((reducedWeylFactors P b l).map (fun f ↦
        (f.1, P.weylGroupToPerm (wordProd P b r)⁻¹ f.2))) ++ reducedWeylFactors P b r := by
  induction l with
  | nil => simp [reducedWeylFactors]
  | cons i l ih =>
    simp [reducedWeylFactors, ih, wordProd_append, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- Every factor in the left part of a length-additive product has
a nonnegative real argument at a real dominant parameter.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem nonneg_coroot_argument_of_reduced_product
    (l r : List b.support)
    (hlen : (inversions P b (wordProd P b l * wordProd P b r)).ncard = l.length + r.length)
    (q : X) (hq : ∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i))
    (f : b.support × ι) (hf : f ∈ reducedWeylFactors P b l) :
    0 ≤ P.toLinearMap q (P.coroot (P.weylGroupToPerm (wordProd P b r)⁻¹ f.2)) := by
  have hfull : (inversions P b (wordProd P b (l ++ r))).ncard = (l ++ r).length := by
    simpa only [wordProd_append, List.length_append] using hlen
  have hmem : (f.1, P.weylGroupToPerm (wordProd P b r)⁻¹ f.2) ∈
      reducedWeylFactors P b (l ++ r) := by
    rw [reducedWeylFactors_append]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  have hp := (reducedWeylFactors_mem_inversions P b (l ++ r) hfull _ hmem).1
  exact nonneg_coroot_pairing_of_positive P b q hq hp

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.nonneg_coroot_argument_of_reduced_product
