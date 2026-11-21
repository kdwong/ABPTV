import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.Data.Real.Basic

/-!
# Strong orthogonality of roots

Home entry: `root_data.strong_orthogonality`.
-/

noncomputable section

/-- Two roots are strongly orthogonal if they are distinct and nonopposite and
neither their sum nor their difference is a root.

Blueprint: root_data.strong_orthogonality
-/
def RootPairing.IsStronglyOrthogonal {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (i j : ι) : Prop :=
  i ≠ j ∧ P.root i ≠ -P.root j ∧
    P.root i + P.root j ∉ Set.range P.root ∧ P.root i - P.root j ∉ Set.range P.root

namespace Langlands.RootData

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Strong orthogonality of roots is symmetric.

Blueprint: root_data.strong_orthogonality
-/
theorem stronglyOrthogonal_symm
    {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (i j : ι) (h : P.IsStronglyOrthogonal i j) :
    P.IsStronglyOrthogonal j i := by
  obtain ⟨hne, hn, hadd, hsub⟩ := h
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  · intro he
    exact hn (by rw [he, neg_neg])
  · simpa only [add_comm] using hadd
  · rintro ⟨k, hk⟩
    apply hsub
    refine ⟨P.reflectionPerm k k, ?_⟩
    rw [P.root_reflectionPerm, P.reflection_apply_self, hk]
    module

end Langlands.RootData
