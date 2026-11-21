import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSimplyLacedRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationDifferential
import Mathlib.Tactic.NoncommRing

/-! # Quarter conjugation on the normalizer tensor space -/

noncomputable section

open scoped TensorProduct
open RootPairing

namespace Langlands.RealCoveringGroups

variable {ι M N E F : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

private theorem tensor_commute (a : Module.End ℂ F) (s : Module.End ℂ E) :
    Commute (a.lTensor E) (s.rTensor F) := by
  show a.lTensor E * s.rTensor F = s.rTensor F * a.lTensor E
  apply TensorProduct.ext'
  intro e f
  simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

/-- A petite Weyl factor makes the bracket of the prescribed tensor
differentials equal to conjugation by the quarter rotation at every
odd Cartan integer.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_tensor_bracket_eq_quarter_conjugation [FiniteDimensional ℝ M]
    (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (b : P.Base) (σ : Representation ℂ P.weylGroup E)
    (hσ : IsPetiteWeylRepresentation P b σ)
    (i j : ι) (hodd : ¬ Even (P.pairingIn ℤ j i))
    (a d : Module.End ℂ F) (haa : a * a = -1) (had : a * d = -(d * a))
    (q : (Module.End ℂ (E ⊗[ℂ] F))ˣ)
    (hq : (q : Module.End ℂ (E ⊗[ℂ] F)) =
      ((Real.sqrt 2 : ℂ) / 2) • ((σ (weylGroup.ofIdx P i)).rTensor F * (1 + a.lTensor E))) :
    let x := a.lTensor E * ((σ (weylGroup.ofIdx P i)).rTensor F - (1 / 2 : ℂ) • 1)
    let y := d.lTensor E * ((σ (weylGroup.ofIdx P j)).rTensor F - (1 / 2 : ℂ) • 1)
    ⁅x, y⁆ = (q : Module.End ℂ (E ⊗[ℂ] F)) * y *
      (↑q⁻¹ : Module.End ℂ (E ⊗[ℂ] F)) := by
  intro x y
  let A := a.lTensor E
  let D := d.lTensor E
  let s := σ (weylGroup.ofIdx P i)
  let t := σ (weylGroup.ofIdx P j)
  let S := s.rTensor F
  let T := t.rTensor F
  let c : ℂ := (Real.sqrt 2 : ℂ) / 2
  have hc : c * c = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [c]
    linear_combination h / 4
  have hL1 : (1 : Module.End ℂ F).lTensor E = 1 := LinearMap.lTensor_id E F
  have hR1 : (1 : Module.End ℂ E).rTensor F = 1 := LinearMap.rTensor_id F E
  have ha : A * A = -1 := by
    change a.lTensor E * a.lTensor E = -1
    rw [← LinearMap.lTensor_mul, haa, ← neg_one_smul ℂ (1 : Module.End ℂ F),
      LinearMap.lTensor_smul, hL1]
    exact neg_one_smul ℂ (1 : Module.End ℂ (E ⊗[ℂ] F))
  have had' : A * D = -(D * A) := by
    change a.lTensor E * d.lTensor E = -(d.lTensor E * a.lTensor E)
    rw [← LinearMap.lTensor_mul, had, ← neg_one_smul ℂ (d * a), LinearMap.lTensor_smul,
      LinearMap.lTensor_mul]
    exact neg_one_smul ℂ (d.lTensor E * a.lTensor E)
  have hs : s * s = 1 := by
    dsimp [s]
    rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have ht : t * t = 1 := by
    dsimp [t]
    rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have hS : S * S = 1 := by
    change s.rTensor F * s.rTensor F = 1
    rw [← LinearMap.rTensor_mul, hs, hR1]
  have hbraid : s * t * s = t * s * t := by
    simpa only [s, t, map_mul] using
      congrArg σ (weylGroup_braid_of_odd_pairingIn P B hlen i j hodd)
  have hsign := hσ.not_containsRootPairSign_of_adjacent P B hlen i j
    ((not_even_pairingIn_iff_areAdjacentRoots P B hlen i j).mp hodd)
  have hp : 1 - s - t + s * t + t * s - s * t * s = 0 := by
    apply (rankTwo_alternating_sum_eq_zero_iff s t hs ht hbraid).mpr
    rw [containsRootPairSign_iff_exists_negative_eigenvector] at hsign
    intro v hv₁ hv₂
    by_contra hv
    exact hsign ⟨v, hv, hv₁, hv₂⟩
  have hp' : 1 - S - T + S * T + T * S - S * T * S = 0 := by
    have hsub (u v : Module.End ℂ E) :
        (u - v).rTensor F = u.rTensor F - v.rTensor F :=
      (LinearMap.rTensorHom F).map_sub u v
    simpa only [hsub, LinearMap.rTensor_add, hR1, LinearMap.rTensor_mul, LinearMap.rTensor_zero,
      S, T] using congrArg (LinearMap.rTensor F) hp
  have hAS : Commute A S := tensor_commute a s
  have hplus : S * (1 + A) * S = 1 + A := by
    have h := (Commute.one_left S).add_left hAS
    rw [mul_assoc, h.eq, ← mul_assoc, hS, one_mul]
  have hprod : (1 + A) * (1 - A) = (2 : ℂ) • (1 : Module.End ℂ (E ⊗[ℂ] F)) := by
    calc
      _ = 1 - A * A := by
        simp only [mul_sub, add_mul, mul_one, one_mul]
        abel
      _ = _ := by rw [ha, sub_neg_eq_add, two_smul]
  have hqinv : (↑q⁻¹ : Module.End ℂ (E ⊗[ℂ] F)) = c • (S * (1 - A)) := by
    have he : (q : Module.End ℂ (E ⊗[ℂ] F)) * (c • (S * (1 - A))) = 1 := by
      rw [show (q : Module.End ℂ (E ⊗[ℂ] F)) = c • (S * (1 + A)) from hq,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc,
        ← mul_assoc (S * (1 + A)) S, hplus, hprod, smul_smul]
      norm_num
    calc
      _ = (↑q⁻¹ : Module.End ℂ (E ⊗[ℂ] F)) *
          ((q : Module.End ℂ (E ⊗[ℂ] F)) * (c • (S * (1 - A)))) := by rw [he, mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  change ⁅A * (S - (1 / 2 : ℂ) • 1), D * (T - (1 / 2 : ℂ) • 1)⁆ = _
  rw [show (q : Module.End ℂ (E ⊗[ℂ] F)) = c • (S * (1 + A)) from hq, hqinv]
  exact petite_rankTwo_bracket_eq_quarter_conjugation A D S T c hc ha had' hS
    hAS (tensor_commute a t) (tensor_commute d s) hp'

end Langlands.RealCoveringGroups
