import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalWeylPetiteness

import TauCeti.Data.Fin.Basic

noncomputable section
open RootPairing
namespace Langlands.RealCoveringGroups

/-- The signed coordinate isomorphism for type C carries each chain
reflection to the corresponding simple root reflection. -/
theorem typeC_signedCoordinates_preserve_simple_reflections
    {n : ℕ} {ι X Y : Type*} [Finite ι] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem]
    (e : Module.Basis (Fin (n + 1)) ℝ X)
    (hroots : Set.range P.root = Langlands.RootData.rootSetC e)
    (b : P.Base) (s : b.support ≃ Fin (n + 1))
    (hs : ∀ i : b.support, P.root i =
      if ((s i : Fin (n + 1)) : ℕ) + 1 < n + 1 then e (s i) - e (Order.succ (s i))
      else e (s i) + e (s i)) (i : b.support) :
    signedPermutationWeylEquiv_of_rootSetC P e hroots (typeBStandardSimpleReflection n (s i)) =
      weylGroup.ofIdx P i := by
  classical
  by_cases h : s i = Fin.last n
  · rw [h, typeBStandardSimpleReflection_last]
    exact signedPermutationWeylEquiv_of_rootSetC_flip P e hroots i (Fin.last n)
      (by simpa [h, two_smul] using hs i)
  · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h
    have hlt : (j.castSucc : ℕ) + 1 < n + 1 := by
      simpa only [Fin.val_castSucc, Nat.add_lt_add_iff_right] using j.isLt
    rw [← hj, typeBStandardSimpleReflection_castSucc]
    exact signedPermutationWeylEquiv_of_rootSetC_swap P e hroots i j.castSucc j.succ
      (by simp [Fin.ext_iff]) (by simpa only [← hj, if_pos hlt, Fin.orderSucc_castSucc] using hs i)


end Langlands.RealCoveringGroups
