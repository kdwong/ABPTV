import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCliffordHomDegrees
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordDegreeSummands
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RepresentationDirectSumSupport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorSummandWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinVolumeLabels

/-! The two chirality alternatives for an exterior power in even rank. -/

noncomputable section

open CliffordAlgebra Matrix Module Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] tensorAddCommGroup
attribute [local instance] directSumTensorAddCommGroup

set_option quotPrecheck false
set_option Elab.async false

private theorem exteriorDegree_unique_of_volumeSign {k m l : ℕ} {ε γ : ℂ}
    (hε : ε ≠ 0) (hm : k = m ∨ k = m + 1) (hl : k = l ∨ k = l + 1)
    (hγ : (-1 : ℂ)^m * ε = γ) (hγ' : (-1 : ℂ)^l * ε = γ) : l = m := by
  have hs (j : ℕ) : (-1 : ℂ)^(j+1) * ε ≠ (-1 : ℂ)^j * ε := by
    intro h
    rw [pow_succ, mul_neg_one, neg_mul] at h
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hε)
      (CharZero.neg_eq_self_iff.mp h)
  by_contra h
  have h' : l = m+1 ∨ m = l+1 := by omega
  rcases h' with h' | h'
  · exact hs m (h' ▸ hγ'.trans hγ.symm)
  · exact hs l (h' ▸ hγ.trans hγ'.symm)

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

local notation "I" => Unit ⊕ J
local notation "O[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "shared" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer shared
local notation "M" => (orthogonalProductSplitWeylAction shared).ker
local notation "p" => ((MonoidHom.fst O[I] O[J]).comp (N).subtype)
local notation "q" => ((MonoidHom.snd O[I] O[J]).comp (N).subtype)
local notation "L[" r "]" => (compactExteriorPowerRepresentation (ι := I) r).comp p
local notation "R[" m "]" => (compactExteriorPowerRepresentation (ι := J) m).comp q
local notation "B[" d "]" =>
  (signedSubsetRepresentation (ι := J) d).comp (typeB_splitWeylEquiv (J := J)).toMonoidHom
local notation "n" => Fintype.card J
local notation "D" => Fin (n / 2 + 1)

variable (w : J → ℝ)

local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q" => QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "ω" => normalizedCoordinateCliffordVolume Q b
local notation "phase[" m "]" => (Complex.I ^ cliffordMonomialSquareExponent n *
  (-1 : ℂ) ^ cliffordMonomialSquareExponent m)

variable (s : G →* spinGroup (QuadraticMap.weightedSumSquares ℝ w))

local notation "u" => (realSpinComplexUnits w).comp s
local notation "Cl" => algebraUnitConjugation u
local notation "f" => fun g ↦ complexCoordinateSpinIsometry w (s g)
local notation "act" => fun g x ↦ algebraUnitConjugation_realSpin_eq_cliffordMap w (s g) x
local notation "P[" h "," m "]" => cliffordExteriorPairSubrepresentation Q b Cl f act h m
local notation "fix[" h "]" => fun g ↦ complexCoordinateSpinIsometry_volume w h (s g)
local notation "comm[" h "]" => fun g ↦ normalizedCoordinateCliffordVolume_commute_even Q b h
  (complexCoordinateSpinUnit w (s g) : CliffordAlgebra Q) (complexCoordinateSpinUnit_mem_even w (s g))
local notation "T[" h "," ε "," γ "]" => cliffordVolumeHomSubrepresentation Q b Cl f act fix[h] ε γ
local notation "S[" F "," h "," ε "]" => (algebraVolumeEigenspace F u ω comm[h] ε).toRepresentation

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- For an ordinary left exterior factor and two half-spin signs,
the right degree selected by the signs gives the full signed subset
multiplicity, with the middle Hodge contribution in the maximal degree. -/
def typeBSpinEvenExteriorMultiplicityEquiv
    (H : Subgroup G) [H.Normal] (t : G →* N) (ht : H.map t = M)
    (horth : ∀ i j, i ≠ j → (Q).IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1) (heven : Even n)
    (hf : ∀ g, (f g).toLinearMap = ((algebraMap ℝ ℂ).mapMatrix (q (t g)).val).toLin')
    (F : CliffordAlgebra Q ≃ₐ[ℂ] Module.End ℂ V)
    (ε γ : ℂ) (hε : ε * ε = 1)
    (k m : ℕ) (hk : 2*k ≤ n) (hm : 2*m ≤ n)
    (hkm : k = m ∨ k = m+1) (hpar : (-1 : ℂ)^m * ε = γ) :
    let φ := QuotientGroup.map H M t ((Subgroup.map_le_iff_le_comap).mp ht.le)
    Representation.Equiv
      (normalizerMultiplicityRepresentation (k := ℂ)
        (F := (⋀[ℂ]^k (I → ℂ)) ⊗[ℂ]
          ↥(algebraVolumeEigenspace F u ω comm[horth] ε).toSubmodule)
        (V := ↥(algebraVolumeEigenspace F u ω comm[horth] γ).toSubmodule) H
        (Representation.tprod ((L[k]).comp t) S[F,horth,ε]) S[F,horth,γ])
      ((B[if k = m then m else n-m]).comp φ) := by
  intro φ
  let α : Representation ℂ G (⋀[ℂ]^k (I → ℂ)) := (L[k]).comp t
  let τ (l : D) := (P[horth,l] ⊓ T[horth,ε,γ]).toRepresentation
  let ν (l : D) := Representation.quotientToInvariants (α.dual.tprod (τ l)) H
  let i : D := ⟨m, by omega⟩
  have hi : i.val = m := rfl
  have hb (l : D) : 2*l.val ≤ n := by have := l.isLt; omega
  have he₀ : ε ≠ 0 := by intro he; simp [he] at hε
  let go (l : D) (hl : 2*l.val < n) (hs : (-1 : ℂ)^l.val * ε = γ) :=
    quotientInvariantsPullbackDualTensorEquiv H M t ht (L[k]) (τ l) (R[l.val])
      (volumeHomExteriorPairRepresentationEquiv Q Cl f act ((q).comp t) hf
        horth hnorm heven fix[horth] l (by omega) ε γ hε hs).symm
  let mid (l : D) (hl : 2*l.val = n) (hs : (-1 : ℂ)^l.val * ε = γ) :=
    let U := compactMiddleExteriorEigenspace (J := J) l.val hl (ε / phase[l.val])
    letI : AddCommGroup U.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    quotientInvariantsPullbackDualTensorEquiv H M t ht (L[k]) (τ l) (U.toRepresentation.comp q)
      (middleVolumeHomHodgeRepresentationEquiv Q Cl f act ((q).comp t) hf
        horth hnorm fix[horth] l hl ε γ hs).symm
  have hz (l : D) (hl : l ≠ i) :
      Subsingleton ↥(invariants ((α.dual.tprod (τ l)).comp H.subtype)) := by
    by_cases hsg : (-1 : ℂ)^l.val * ε = γ
    · have hne : ¬ (k = l.val ∨ k = l.val+1) := fun hk' ↦
        hl (Fin.ext ((exteriorDegree_unique_of_volumeSign he₀ hkm hk' hpar hsg).trans hi.symm))
      rcases lt_or_eq_of_le (hb l) with hlo | hlo
      · have hz' := typeBExteriorDualTensor_invariants_subsingleton (J := J) k l.val
          (by omega) (hb l) hne
        exact ⟨fun x y ↦ (go l hlo hsg).injective (hz'.elim _ _)⟩
      · have hz' := typeBExteriorRightHodge_invariants_subsingleton (J := J) k l.val
          (by omega) hlo (ε / phase[l.val]) hne
        exact ⟨fun x y ↦ (mid l hlo hsg).injective (hz'.elim _ _)⟩
    · haveI : Subsingleton ↥(P[horth,l] ⊓ T[horth,ε,γ]).toSubmodule :=
        volumeHomExteriorPairSubrepresentation_subsingleton Q Cl f act horth heven
          fix[horth] l ε γ hsg
      infer_instance
  let e := rightHalfSpinMultiplicityDirectSumEquiv w s horth H α F hnorm heven ε γ hε
  refine e.trans ((representationDirectSumSingleEquiv ν i hz).trans ?_)
  have hs : (-1 : ℂ)^i.val * ε = γ := hpar
  by_cases hlo : 2 * i.val < n
  · refine (go i hlo hs).trans ?_
    by_cases h : k = m
    · have hk' : i.val + false.toNat = k := by simp [hi, h]
      have hn' : ¬ (i.val + false.toNat = (n+1)/2 ∧ i.val = n/2) := by omega
      let e' := typeBExteriorDualTensorFixedEquiv (J := J) i.val m false
        (by omega) (hb i) hn' hi.symm
      have e'' : Representation.Equiv ((Representation.tprod (Representation.dual L[k]) R[i.val]).quotientToInvariants M)
          B[if k=m then m else n-m] := by
        let degreeEquivalence (rd : ℕ × ℕ) := Representation.Equiv (A := ℂ) (G := N ⧸ M)
          ((Representation.tprod (Representation.dual L[rd.1]) R[i.val]).quotientToInvariants M)
          B[rd.2]
        have hindices : (i.val + false.toNat, m) = (k, if k=m then m else n-m) :=
          Prod.ext hk' (by rw [if_pos h])
        exact (congrArg degreeEquivalence hindices).mp e'
      exact Representation.Equiv.mk e''.toLinearEquiv
        (fun g ↦ e''.toIntertwiningMap.isIntertwining' (φ g))
    · have hk' : i.val + true.toNat = k := by simp; omega
      have hn' : ¬ (i.val + true.toNat = (n+1)/2 ∧ i.val = n/2) := by omega
      let e' := typeBExteriorDualTensorFixedEquiv (J := J) i.val (n-m) true
        (by omega) (hb i) hn' (by simp; omega)
      have e'' : Representation.Equiv ((Representation.tprod (Representation.dual L[k]) R[i.val]).quotientToInvariants M)
          B[if k=m then m else n-m] := by
        let degreeEquivalence (rd : ℕ × ℕ) := Representation.Equiv (A := ℂ) (G := N ⧸ M)
          ((Representation.tprod (Representation.dual L[rd.1]) R[i.val]).quotientToInvariants M)
          B[rd.2]
        have hindices : (i.val + true.toNat, n-m) = (k, if k=m then m else n-m) :=
          Prod.ext hk' (by rw [if_neg h])
        exact (congrArg degreeEquivalence hindices).mp e'
      exact Representation.Equiv.mk e''.toLinearEquiv
        (fun g ↦ e''.toIntertwiningMap.isIntertwining' (φ g))
  · have hlo : 2 * i.val = n := by have := hb i; omega
    refine (mid i hlo hs).trans ?_
    have hk' : k = i.val := by omega
    have h : k = m := hk'.trans hi
    have hn : n = 2*i.val + false.toNat := by simp; omega
    let U := compactMiddleExteriorEigenspace (J := J) i.val hlo (ε / phase[i.val])
    letI : AddCommGroup U.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    have hsq : (ε / phase[i.val]) * (ε / phase[i.val]) = (-1 : ℂ)^(i.val + false.toNat) := by
      simpa only [hlo, Bool.toNat_false, add_zero] using
        typeB_middleHodgeEigenvalue_sq i.val ε hε
    let e' := typeBExteriorRightMiddleFixedEquiv (J := J) i.val hn (ε / phase[i.val]) hsq
    have e'' : Representation.Equiv ((Representation.tprod (Representation.dual L[k]) (U.toRepresentation.comp q)).quotientToInvariants M)
        B[if k=m then m else n-m] := by
      let degreeEquivalence (rd : ℕ × ℕ) := Representation.Equiv (A := ℂ) (G := N ⧸ M)
        ((Representation.tprod (Representation.dual L[rd.1])
          (U.toRepresentation.comp q)).quotientToInvariants M) B[rd.2]
      have hindices : (i.val, i.val) = (k, if k=m then m else n-m) :=
        Prod.ext hk'.symm (hi.trans (if_pos h).symm)
      exact (congrArg degreeEquivalence hindices).mp e'
    exact Representation.Equiv.mk e''.toLinearEquiv
      (fun g ↦ e''.toIntertwiningMap.isIntertwining' (φ g))

end Langlands.RealCoveringGroups
