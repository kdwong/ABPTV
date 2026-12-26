import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalWeylPetiteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer

/-! # Orthogonal compact quarter turns for a prescribed root base -/

noncomputable section

open Equiv Matrix RootPairing

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y)

/-- An isomorphism from the root Weyl group is determined by its values on
the simple reflections. -/
theorem weylMulEquiv_eq_of_simple_reflections [Fintype ι] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {W : Type*} [Group W]
    {f g : P.weylGroup ≃* W} (h : ∀ i : b.support, f (weylGroup.ofIdx P i) =
      g (weylGroup.ofIdx P i)) : f = g := by
  have he : f.toMonoidHom = g.toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense (TauCeti.weylGroup_eq_closure_simple P b).symm
    rintro _ ⟨i, rfl⟩
    exact h i
  ext w
  exact DFunLike.congr_fun he w

variable {U V A J : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

section TypeB

variable {n : ℕ}
local notation "Jᵦ" => Fin (n + 1)
local notation "Aᵦ" => Unit ⊕ Jᵦ
local notation "eB" => (Function.Embedding.inr : Jᵦ ↪ Aᵦ)
local notation "Nᵦ" => orthogonalProductSplitNormalizer eB
set_option quotPrecheck false in
local notation "Mᵦ" => (orthogonalProductSplitWeylAction eB).ker
set_option quotPrecheck false in
local notation "qB" => (typeB_splitWeylEquiv (J := Jᵦ))

/-- On the ordered simple roots of the type B coordinate base, the
signed coordinate identification has the standard reflection values.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem signedPermutationWeylEquiv_of_rootSetB_simple
    [Finite ι] [P.IsRootSystem]
    (e : Module.Basis Jᵦ ℝ X) (hroots : Set.range P.root = Langlands.RootData.rootSetB e)
    (b : P.Base) (s : b.support ≃ Jᵦ)
    (hr : ∀ i : b.support, P.root i =
      if ((s i : Jᵦ) : ℕ) + 1 < n + 1 then e (s i) - e (Order.succ (s i)) else e (s i))
    (i : b.support) :
    signedPermutationWeylEquiv_of_rootSetB P e hroots (typeBStandardSimpleReflection n (s i)) =
      weylGroup.ofIdx P i := by
  classical
  by_cases h : s i = Fin.last n
  · rw [h, typeBStandardSimpleReflection_last]
    exact signedPermutationWeylEquiv_of_rootSetB_flip P e hroots i (Fin.last n)
      (by simpa [h] using hr i)
  · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h
    have hlt : (j.castSucc : ℕ) + 1 < n + 1 := by
      simpa only [Fin.val_castSucc, Nat.add_lt_add_iff_right] using j.isLt
    rw [← hj, typeBStandardSimpleReflection_castSucc]
    exact signedPermutationWeylEquiv_of_rootSetB_swap P e hroots i j.castSucc j.succ
      (by simp [Fin.ext_iff]) (by simpa only [← hj, if_pos hlt, Fin.orderSucc_castSucc] using hr i)

end TypeB

end Langlands.RealCoveringGroups
