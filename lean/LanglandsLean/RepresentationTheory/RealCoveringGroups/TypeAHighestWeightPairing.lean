import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.FiniteTensorProductDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAExteriorHighestWeightOrbits
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedPlaneCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannHighestWeights

noncomputable section

open Matrix Module LieAlgebra.Orthogonal

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "a" => typeAConsecutivePairIndex (n := n)

private def decreasingPairHeight (l : ℕ) (i : Fin l) : ℝ := (l : ℝ) - i.val

private theorem decreasingPairHeight_pos (l : ℕ) (i : Fin l) :
    0 < decreasingPairHeight l i := by
  have hi : (i.val : ℝ) < (l : ℝ) := by exact_mod_cast i.isLt
  exact sub_pos.mpr hi

private theorem decreasingPairHeight_strictAnti (l : ℕ) :
    StrictAnti (decreasingPairHeight l) := by
  intro i j hij
  have ht : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
  exact sub_lt_sub_left ht _

/-- The signed decreasing heights of the canonical even paired basis. -/
def evenDecreasingPairHeight (l : ℕ) : Fin l ⊕ Fin l → ℝ :=
  Sum.elim (fun i ↦ -decreasingPairHeight l i) (decreasingPairHeight l)

private theorem evenDecreasingPairHeight_ne_zero (l : ℕ) (x : Fin l ⊕ Fin l) :
    evenDecreasingPairHeight l x ≠ 0 := by
  rcases x with i | i
  · exact neg_ne_zero.mpr (decreasingPairHeight_pos l i).ne'
  · exact (decreasingPairHeight_pos l i).ne'

theorem evenDecreasingPairHeight_injective (l : ℕ) :
    Function.Injective (evenDecreasingPairHeight l) := by
  rintro (i | i) (j | j) hij
  · exact congrArg Sum.inl ((decreasingPairHeight_strictAnti l).injective (neg_injective hij))
  · change -decreasingPairHeight l i = decreasingPairHeight l j at hij
    linarith [decreasingPairHeight_pos l i, decreasingPairHeight_pos l j]
  · change decreasingPairHeight l i = -decreasingPairHeight l j at hij
    linarith [decreasingPairHeight_pos l i, decreasingPairHeight_pos l j]
  · exact congrArg Sum.inr ((decreasingPairHeight_strictAnti l).injective hij)

/-- The consecutive standard coordinate planes admit paired isotropic
coordinates and a strictly decreasing choice of positive heights.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeA_consecutivePairing_height_comparison :
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (F : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (b : Basis J ℂ (J → ℂ)),
      (∀ i, opp (p i) = (a i).castSucc ∧ p i = (a i).succ) ∧
      ((∃ x, opp x = x) → 2 * ((n+1)/2) + 1 = n+1) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, 0 < h (p i)) ∧ (∀ x, 0 < h x → ∃ i, p i = x) ∧ StrictAnti (h ∘ p) ∧
      (∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ) =
        Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1)) ∧
      (∀ i x, (x = p i ∨ x = opp (p i)) → ∃ u c : ℂ, c * c = -1 ∧
        b x = u • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i)))) ∧
      ∀ i x, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x := by
  let l := (n+1)/2
  suffices aux : ∀ {T : Type} [Fintype T] [DecidableEq T] (f : T ≃ J)
      (opp : T → T) (ho : Function.Involutive opp) (p : P ↪ T)
      (h : T → ℝ) (hpair : ∀ i, f (opp (p i)) = (a i).castSucc ∧ f (p i) = (a i).succ)
      (hfix : (∃ x, opp x = x) → 2 * l + 1 = n+1)
      (hh : ∀ x, h (opp x) = -h x) (hi : Function.Injective h)
      (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
      (hanti : StrictAnti (h ∘ p))
      (F : so T ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (b : Basis T ℂ (T → ℂ))
      (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix T T ℂ) =
        Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
      (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ u c : ℂ, c * c = -1 ∧
        b x = u • (Pi.basisFun ℂ T (p i) + c • Pi.basisFun ℂ T (opp (p i))))
      (heig : ∀ i x,
        (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix T T ℂ).toLin' (b x) =
          (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x),
      _ by
    by_cases hn : 2 * l = n+1
    · obtain ⟨f, hL, hR⟩ := exists_typeAEvenPairingEquiv n hn
      let p : P ↪ (Fin l ⊕ Fin l) := ⟨Sum.inr, Sum.inr_injective⟩
      obtain ⟨F, b, hF, hb, heig⟩ := exists_orthogonalEvenPairedPlaneCoordinates (κ := P)
      refine aux f orthogonalEvenOpposite orthogonalEvenOpposite_involutive p
        (evenDecreasingPairHeight l) (fun i ↦ ⟨hL i, hR i⟩) ?_ ?_
        (evenDecreasingPairHeight_injective l) (decreasingPairHeight_pos l) ?_
        (decreasingPairHeight_strictAnti l) F b hF hb heig
      · rintro ⟨(i | i), hi⟩ <;> cases hi
      · rintro (i | i) <;> simp [evenDecreasingPairHeight, orthogonalEvenOpposite]
      · rintro (i | i) hi
        · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos l i).le) hi).elim
        · exact ⟨i, rfl⟩
    · have hn' : 2 * l + 1 = n+1 := by dsimp only [l] at *; omega
      obtain ⟨f, hL, hR⟩ := exists_typeAOddPairingEquiv n hn'
      let T := Unit ⊕ (Fin l ⊕ Fin l)
      let p : P ↪ T := ⟨fun i ↦ .inr (.inr i), fun _ _ hi ↦ Sum.inr.inj (Sum.inr.inj hi)⟩
      let h : T → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight l)
      obtain ⟨F, b, hF, hb, heig⟩ := exists_orthogonalOddPairedPlaneCoordinates (κ := P)
      refine aux f orthogonalOddOpposite orthogonalOddOpposite_involutive p h
        (fun i ↦ ⟨hL i, hR i⟩) (fun _ ↦ hn') ?_ ?_ (decreasingPairHeight_pos l) ?_
        (decreasingPairHeight_strictAnti l) F b hF hb heig
      · rintro (u | (i | i)) <;>
          simp [h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
      · rintro (u | x) (v | y) he
        · exact congrArg Sum.inl (Subsingleton.elim u v)
        · exact (evenDecreasingPairHeight_ne_zero l y he.symm).elim
        · exact (evenDecreasingPairHeight_ne_zero l x he).elim
        · exact congrArg Sum.inr (evenDecreasingPairHeight_injective l he)
      · rintro (u | (i | i)) hi
        · exact (lt_irrefl (0 : ℝ) hi).elim
        · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos l i).le) hi).elim
        · exact ⟨i, rfl⟩
  intro T _ _ f opp ho p h hpair hfix hh hi hpos hsurj hanti F b hF hb heig
  let opp' := f ∘ opp ∘ f.symm
  let ho' : Function.Involutive opp' := fun x ↦ by
    simp only [opp', Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  let p' := p.trans f.toEmbedding
  let h' := h ∘ f.symm
  obtain ⟨F', b', hF', hb', heig'⟩ := exists_orthogonalPairedPlanes_reindex f opp ho p F hF b hb heig
  have hp' (i : P) : h' (p' i) = h (p i) := by
    change h (f.symm (f (p i))) = h (p i)
    rw [Equiv.symm_apply_apply]
  refine ⟨opp', ho', p', h', F', b', ?_, ?_, ?_, hi.comp f.symm.injective, ?_, ?_, ?_,
    hF', hb', heig'⟩
  · intro i
    change f (opp (f.symm (f (p i)))) = _ ∧ f (p i) = _
    rw [Equiv.symm_apply_apply]
    exact hpair i
  · rintro ⟨x, hx⟩
    apply hfix
    refine ⟨f.symm x, ?_⟩
    exact f.injective (hx.trans (f.apply_symm_apply x).symm)
  · intro x
    simp only [h', opp', Function.comp_apply, Equiv.symm_apply_apply, hh]
  · intro i
    rw [hp']
    exact hpos i
  · intro x hx
    obtain ⟨i, he⟩ := hsurj (f.symm x) hx
    exact ⟨i, (congrArg f he).trans (f.apply_symm_apply x)⟩
  · intro i j hij
    change h' (p' j) < h' (p' i)
    rw [hp', hp']
    exact hanti hij

end Langlands.RealCoveringGroups
