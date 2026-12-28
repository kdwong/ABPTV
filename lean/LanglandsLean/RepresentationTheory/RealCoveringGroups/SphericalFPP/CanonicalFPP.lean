import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Products
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.RootDirection
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.LeviWords
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReducedFactors

/-! # The FPP obstruction for the actual finite root system

The longest element, opposition permutation, complementary Levi, its
reduced expression, all positive coroots, and the deformation direction
are constructed from the prescribed root system. The only operator
hypotheses are the Section 13 Hermitian identity and normalized reduced-word
factorization on the embedded reflection representation.
This is a constituent of task 11 of the fixed proof inventory.
-/

noncomputable section

open RootPairing TauCeti Matrix
open scoped NNReal ComplexOrder

namespace Langlands.RealCoveringGroups

variable {ι X Y n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] (b : P.Base)

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

/-- A positive coroot on which the indicator direction is positive
contains a violated simple coroot with positive integral coefficient. -/
theorem one_lt_pairing_of_fpp_direction_pos
    (ν η : X) (hdom : ∀ i : b.support, 0 ≤ P.toLinearMap ν (P.coroot i))
    (hη : ∀ i : b.support, P.toLinearMap η (P.coroot i) =
      if 1 < P.toLinearMap ν (P.coroot i) then 1 else 0)
    (i : ι) (hi : b.IsPos i) (hpos : 0 < P.toLinearMap η (P.coroot i)) :
    1 < P.toLinearMap ν (P.coroot i) := by
  classical
  obtain ⟨c, hc⟩ := exists_positive_coroot_coefficients P b hi
  have hbad : ∃ j : b.support, 1 ≤ c j ∧ 1 < P.toLinearMap ν (P.coroot j) := by
    by_contra hn
    have he : P.toLinearMap η (P.coroot i) = 0 := by
      rw [hc, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_nsmul, hη]
      by_cases hj : 1 < P.toLinearMap ν (P.coroot j)
      · have hz : c j = 0 := by
          by_contra hz
          exact hn ⟨j, Nat.one_le_iff_ne_zero.mpr hz, hj⟩
        simp [hz]
      · simp [hj]
    linarith
  obtain ⟨j, hj, hνj⟩ := hbad
  have he : P.toLinearMap ν (P.coroot i) =
      ∑ k : b.support, (c k : ℝ) * P.toLinearMap ν (P.coroot k) := by
    rw [hc, map_sum]
    simp only [map_nsmul, nsmul_eq_mul]
  rw [he]
  exact one_lt_sum_coroot_pairing c _ hdom j hj hνj

/-- Products of the actual simple-reflection matrices equal the matrix
of the prescribed Weyl product. -/
theorem simple_matrix_product_eq
    (ρ : P.weylGroup →* Matrix n n ℂ) (l : List b.support) :
    (l.map (fun i : b.support ↦ ρ (RootPairing.weylGroup.ofIdx P i))).prod = ρ (wordProd P b l) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, wordProd_cons, map_mul, ih]

/-- The Cartan long form is not nonnegative at a real dominant parameter
outside the fundamental parallelepiped. All root-theoretic witnesses are
constructed, including at reducibility parameters.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem canonical_cartan_fpp_obstruction
    (ρ : P.weylGroup →* Matrix n n ℂ)
    (j : X →ₗ[ℝ] (n → ℂ)) (hj : Function.Injective j)
    (hρj : ∀ w x, ρ w *ᵥ j x = j (w • x))
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (A : X → Matrix n n ℂ)
    (h13_6 : ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      w₀ • q = -q → (A q).IsHermitian)
    (h13_3_12 : ∀ (uL lL : List b.support),
      wordProd P b uL * wordProd P b lL = w₀ →
      uL.length = (inversions P b (wordProd P b uL)).ncard →
      lL.length = (inversions P b (wordProd P b lL)).ncard →
      uL.length + lL.length = (inversions P b w₀).ncard →
      ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      A q =
        ((reducedWeylFactors P b uL).map (fun f ↦
          R[ρ (RootPairing.weylGroup.ofIdx P f.1),
            ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℝ) : ℂ)])).prod *
        ((reducedWeylFactors P b lL).map (fun f ↦
          R[ρ (RootPairing.weylGroup.ofIdx P f.1),
            ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ)])).prod)
    (ν : X) (hdom : ∀ i : b.support, 0 ≤ P.toLinearMap ν (P.coroot i))
    (hopp : w₀ • ν = -ν) (hbad : ∃ i : b.support, 1 < P.toLinearMap ν (P.coroot i)) :
    ¬ (A ν).PosSemidef := by
  classical
  let := P.indexNeg
  obtain ⟨op, _, hop⟩ := exists_opposition_permutation P b w₀ hw₀
  have hνop := opposition_coroot_values_of_longest_reverses P b w₀ ν hopp op hop
  obtain ⟨η, hηne, hηop, hη⟩ := exists_canonical_fpp_direction P b w₀ hw₀ ν op hop hνop hbad
  have hηdom (i : b.support) : 0 ≤ P.toLinearMap η (P.coroot i) := by
    rw [hη]; split_ifs <;> norm_num
  obtain ⟨wL, hwL, _, hLflip⟩ := exists_longest_levi_weyl_element P b η hηdom
  have hwL2 := longest_levi_square_eq_one P b η hηdom wL hwL hLflip
  have hwLinv : wL⁻¹ = wL := inv_eq_of_mul_eq_one_right hwL2
  let u := w₀ * wL⁻¹
  obtain ⟨uL, huL, huLen⟩ := exists_word_length_eq_inversion_count P b u
  obtain ⟨lL, hlL, hlLen, hlzero⟩ := exists_reduced_stabilizer_word P b η hηdom wL hwL
  have huLenWord : uL.length = (inversions P b (wordProd P b uL)).ncard := by rwa [huL]
  have hlLenWord : lL.length = (inversions P b (wordProd P b lL)).ncard := by rwa [hlL]
  have hprod : wordProd P b uL * wordProd P b lL = w₀ := by rw [huL, hlL]; simp [u]
  have hlength : uL.length + lL.length = (inversions P b w₀).ncard := by
    rw [huLen, hlLen]
    exact longest_factorization_length_additive P b w₀ hw₀ wL
  let outs := reducedWeylFactors P b uL
  let levs := reducedWeylFactors P b lL
  let β (f : b.support × ι) := P.weylGroupToPerm wL⁻¹ f.2
  have hout (f : b.support × ι) (hf : f ∈ outs) :
      b.IsPos (β f) ∧ 0 < P.toLinearMap η (P.coroot (β f)) := by
    have hinv := reducedWeylFactors_mem_inversions P b uL huLenWord.symm f hf
    rw [huL, show u = w₀ * wL⁻¹ from rfl,
      inversions_longest_mul_inv P b w₀ hw₀, mem_posRoots_sdiff_inversions] at hinv
    have hz : P.toLinearMap η (P.coroot f.2) ≠ 0 := by
      intro hz
      have hn := (hLflip f.2 hinv.1).mpr hz
      rw [hwLinv] at hinv
      exact hn hinv.2
    refine ⟨hinv.2, ?_⟩
    rw [coroot_pairing_eq_of_stabilizer P η wL⁻¹
      ((MulAction.stabilizer P.weylGroup η).inv_mem hwL)]
    exact lt_of_le_of_ne (nonneg_coroot_pairing_of_positive P b η hηdom hinv.1) (Ne.symm hz)
  have hlev (f : b.support × ι) (hf : f ∈ levs) :
      b.IsPos f.2 ∧ P.toLinearMap η (P.coroot f.2) = 0 := by
    have hinv := reducedWeylFactors_mem_inversions P b lL hlLenWord.symm f hf
    rw [hlL] at hinv
    exact ⟨hinv.1, (hLflip f.2 hinv.1).mp hinv.2⟩
  let S (f : b.support × ι) := ρ (RootPairing.weylGroup.ofIdx P f.1)
  let a (f : b.support × ι) := P.toLinearMap ν (P.coroot (β f))
  let d (f : b.support × ι) := P.toLinearMap η (P.coroot (β f))
  let zL (f : b.support × ι) : ℂ := P.toLinearMap ν (P.coroot f.2)
  let C := (levs.map (fun f ↦ R[S f,zL f])).prod
  let At : ℝ≥0 → Matrix n n ℂ := fun t ↦ A (ν + (t : ℝ) • η)
  have hpathdom (t : ℝ≥0) (i : b.support) :
      0 ≤ P.toLinearMap (ν + (t : ℝ) • η) (P.coroot i) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (hdom i) (mul_nonneg t.coe_nonneg (hηdom i))
  have hfactor (t : ℝ≥0) : At t =
      (outs.map (fun f ↦ R[S f,((a f + d f * (t : ℝ) : ℝ) : ℂ)])).prod * C := by
    change A (ν + (t : ℝ) • η) = _
    rw [h13_3_12 uL lL hprod huLenWord hlLenWord hlength]
    · congr 1
      · apply congrArg List.prod
        apply List.map_congr_left
        intro f hf
        simp only [hlL, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, mul_comm (t : ℝ)]
        rfl
      · apply congrArg List.prod
        apply List.map_congr_left
        intro f hf
        have hz := (hlev f hf).2
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          hz, smul_zero, add_zero]
        rfl
    · exact hpathdom t
  have hH (t : ℝ≥0) : (At t).IsHermitian := by
    apply h13_6 _ (hpathdom t)
    rw [smul_add, hopp, smul_comm w₀ (t : ℝ) η, hηop, smul_neg, neg_add]
  let v := j η
  have hv : v ≠ 0 := fun hz ↦ hηne (hj (hz.trans j.map_zero.symm))
  have hfix (f : b.support × ι) (hf : f ∈ levs) : S f *ᵥ v = v := by
    rw [hρj]
    congr 1
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      P.reflection_apply]
    have hletter : f.1 ∈ lL := by
      have hm := List.mem_map_of_mem (f := Prod.fst) hf
      rwa [reducedWeylFactors_letters] at hm
    change η - P.toLinearMap η (P.coroot f.1) • P.root f.1 = η
    rw [hlzero f.1 hletter, zero_smul, sub_zero]
  have hregular (f : b.support × ι) (hf : f ∈ levs) : 1 + zL f ≠ 0 := by
    have hz : 0 ≤ P.toLinearMap ν (P.coroot f.2) :=
      nonneg_coroot_pairing_of_positive P b ν hdom (hlev f hf).1
    have hr : (1 : ℝ) + P.toLinearMap ν (P.coroot f.2) ≠ 0 := by linarith
    dsimp only [zL]
    exact_mod_cast hr
  have hCv : C *ᵥ v = v :=
    prod_normalizedWeylFactor_matrix_mulVec_eq_of_fixed levs S zL hregular v hfix
  have houts : (outs.map S).prod = ρ u := by
    dsimp only [outs, S]
    calc
      _ = (((reducedWeylFactors P b uL).map Prod.fst).map
          (fun i : b.support ↦ ρ (RootPairing.weylGroup.ofIdx P i))).prod := by
        rw [List.map_map]
        rfl
      _ = ρ u := by
        rw [reducedWeylFactors_letters, simple_matrix_product_eq, huL]
  have hopv : (outs.map S).prod *ᵥ v = -v := by
    rw [houts, hρj]
    have he : u • η = -η := by
      rw [show u = w₀ * wL⁻¹ from rfl, mul_smul,
        MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer P.weylGroup η).inv_mem hwL), hηop]
    rw [he, map_neg]
  have hn := not_posSemidef_of_reflection_product outs S a d
    (fun f _ ↦ by dsimp [S]; rw [← map_mul, RootPairing.weylGroup.ofIdx_mul_self, map_one])
    (fun f hf ↦ one_lt_pairing_of_fpp_direction_pos P b ν η hdom hη (β f)
      (hout f hf).1 (hout f hf).2)
    (fun f hf ↦ (hout f hf).2) C At hfactor hH v hv hCv hopv
  simpa only [At, NNReal.coe_zero, zero_smul, add_zero] using hn

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.canonical_cartan_fpp_obstruction
