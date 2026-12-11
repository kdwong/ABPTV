import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# The rank-two relation for petite compact representations

For an adjacent pair of simple roots of equal length, the two Cartan
operators of the pseudospherical extension square to minus one and
anticommute. The operators of the two simple reflections act on the Weyl
factor. The compact double-bracket relation for the tensor representation
is equivalent to vanishing of the alternating sum on the Weyl factor.

Home node: `unitary_shimura.petite_rank_two_relations`.
-/

namespace Langlands.RealCoveringGroups

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

/-- The commutator of products of two anticommuting factors and two commuting opposite factors. -/
theorem bracket_of_anticommuting_factors {R : Type*} [Ring R]
    (a b u v : R) (hab : a * b = -(b * a)) (hav : Commute a v) (hbu : Commute b u) :
    ⁅a * u, b * v⁆ = a * b * (u * v + v * u) := by
  rw [Ring.lie_def, show a * u * (b * v) = a * b * (u * v) by
    rw [← mul_assoc (a * u), mul_assoc a, hbu.eq.symm, ← mul_assoc a, mul_assoc],
    show b * v * (a * u) = -(a * b * (v * u)) by
      rw [← mul_assoc (b * v), mul_assoc b, hav.eq.symm, ← mul_assoc b,
        show b * a = -(a * b) by rw [hab, neg_neg], neg_mul, neg_mul, mul_assoc]]
  rw [sub_neg_eq_add, mul_add]

private theorem double_bracket_of_anticommuting_factors {R : Type*} [Ring R]
    (a b u v : R) (haa : a * a = -1) (hab : a * b = -(b * a))
    (hau : Commute a u) (hav : Commute a v) (hbu : Commute b u) :
    ⁅a * u, ⁅a * u, b * v⁆⁆ = -(b * (u * (u * v + v * u) + (u * v + v * u) * u)) := by
  have habv (w : R) (haw : Commute a w) : ⁅a * u, b * w⁆ = a * b * (u * w + w * u) :=
    bracket_of_anticommuting_factors a b u w hab haw hbu
  have h : Commute a (u * v + v * u) := (hau.mul_right hav).add_right (hav.mul_right hau)
  rw [habv v hav, show a * b * (u * v + v * u) = a * (b * (u * v + v * u)) by
    rw [mul_assoc]]
  rw [show ⁅a * u, a * (b * (u * v + v * u))⁆ =
      a * ⁅a * u, b * (u * v + v * u)⁆ by
    have hc : (a * u) * a = a * (a * u) := by rw [mul_assoc, ← hau.eq]
    rw [Ring.lie_def, Ring.lie_def, mul_sub, ← mul_assoc (a * u) a, hc, mul_assoc a (a * u),
      mul_assoc a (b * (u * v + v * u))]]
  rw [habv _ h, ← mul_assoc a, ← mul_assoc a a b, haa, neg_mul, one_mul, neg_mul]

/-- The compact relation for the doubled infinitesimal operators is a left
multiple of the alternating sum for the two involutions.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_rankTwo_double_bracket {R : Type*} [Ring R] (a b s t : R)
    (haa : a * a = -1) (hab : a * b = -(b * a)) (hss : s * s = 1)
    (has : Commute a s) (hat : Commute a t) (hbs : Commute b s) :
    ⁅a * (2 * s - 1), ⁅a * (2 * s - 1), b * (2 * t - 1)⁆⁆ + 4 * (b * (2 * t - 1)) =
      b * (16 * (1 - s - t + s * t + t * s - s * t * s)) := by
  have hau : Commute a (2 * s - 1) := ((Commute.ofNat_right a 2).mul_right has).sub_right
    (Commute.one_right a)
  have hav : Commute a (2 * t - 1) := ((Commute.ofNat_right a 2).mul_right hat).sub_right
    (Commute.one_right a)
  have hbu : Commute b (2 * s - 1) := ((Commute.ofNat_right b 2).mul_right hbs).sub_right
    (Commute.one_right b)
  have h4 : (4 : R) * b = b * 4 := by noncomm_ring
  rw [double_bracket_of_anticommuting_factors _ _ _ _ haa hab hau hav hbu,
    ← mul_neg, ← mul_assoc (4 : R), h4, mul_assoc b, ← mul_add]
  congr 1
  calc
    _ = 16 * (1 - s - t + s * t + t * s - s * t * s) +
        8 * ((s * s - 1) * (1 - t) + (1 - t) * (s * s - 1)) := by noncomm_ring
    _ = _ := by rw [hss]; simp

/-- The difference between quarter-rotation conjugation and the first
compact bracket is also a multiple of the alternating sum. The identity is
written with integral coefficients by scaling the generators and rotations.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_rankTwo_quarter_conjugation {R : Type*} [Ring R] (a b s t : R)
    (haa : a * a = -1) (hab : a * b = -(b * a)) (hss : s * s = 1)
    (has : Commute a s) (hat : Commute a t) (hbs : Commute b s) :
    (s * (1 + a)) * (b * (2 * t - 1)) * (s * (1 - a)) -
      ⁅a * (2 * s - 1), b * (2 * t - 1)⁆ =
      -(a * b * (4 * (1 - s - t + s * t + t * s - s * t * s))) := by
  let u := 2 * s - 1
  let v := 2 * t - 1
  change s * (1 + a) * (b * v) * (s * (1 - a)) - ⁅a * u, b * v⁆ = _
  have hav : Commute a v := ((Commute.ofNat_right a 2).mul_right hat).sub_right
    (Commute.one_right a)
  have hbu : Commute b u := ((Commute.ofNat_right b 2).mul_right hbs).sub_right
    (Commute.one_right b)
  have hba : b * a = -(a * b) := by rw [hab, neg_neg]
  have haba : a * b * a = b := by
    rw [mul_assoc, hba, mul_neg, ← mul_assoc, haa, neg_mul, one_mul, neg_neg]
  have hhead : (1 + a) * b * (1 - a) = 2 * (a * b) := by
    calc
      _ = b + a * b - b * a - a * b * a := by noncomm_ring
      _ = _ := by rw [hba, haba]; noncomm_ring
  have htail : (v * s) * (1 - a) = (1 - a) * (v * s) :=
    ((Commute.one_right (v * s)).sub_right (hav.mul_right has).symm).eq
  have hsab : s * (a * b) = (a * b) * s := by
    rw [← mul_assoc s a b, has.eq.symm, mul_assoc a s b, hbs.eq.symm, ← mul_assoc a b s]
  have hc : s * (1 + a) * (b * v) * (s * (1 - a)) = a * b * (2 * (s * v * s)) := by
    calc
      _ = s * (((1 + a) * b) * ((v * s) * (1 - a))) := by noncomm_ring
      _ = s * (((1 + a) * b) * ((1 - a) * (v * s))) := by rw [htail]
      _ = s * (((1 + a) * b * (1 - a)) * (v * s)) := by noncomm_ring
      _ = s * ((2 * (a * b)) * (v * s)) := by rw [hhead]
      _ = (2 : R) * (s * (a * b)) * (v * s) := by noncomm_ring
      _ = _ := by rw [hsab]; noncomm_ring
  rw [hc, bracket_of_anticommuting_factors a b u v hab hav hbu, ← mul_sub, ← mul_neg]
  congr 1
  calc
    _ = -(4 * (1 - s - t + s * t + t * s - s * t * s)) - 2 * (s * s - 1) := by
      dsimp [u, v]
      noncomm_ring
    _ = _ := by rw [hss]; simp

/-- When the alternating sum vanishes, the bracket of the prescribed
infinitesimal operators equals quarter-rotation conjugation.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_rankTwo_bracket_eq_quarter_conjugation {R : Type*} [Ring R] [Algebra ℂ R]
    (a b s t : R) (c : ℂ) (hc : c * c = 1 / 2)
    (haa : a * a = -1) (hab : a * b = -(b * a)) (hss : s * s = 1)
    (has : Commute a s) (hat : Commute a t) (hbs : Commute b s)
    (hp : 1 - s - t + s * t + t * s - s * t * s = 0) :
    ⁅a * (s - (1 / 2 : ℂ) • 1), b * (t - (1 / 2 : ℂ) • 1)⁆ =
      (c • (s * (1 + a))) * (b * (t - (1 / 2 : ℂ) • 1)) * (c • (s * (1 - a))) := by
  have hscale (u v : R) : u * (v - (1 / 2 : ℂ) • 1) =
      (1 / 2 : ℂ) • (u * (2 * v - 1)) := by
    rw [← Algebra.mul_smul_comm, smul_sub, two_mul, ← two_smul ℂ v, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hb := petite_rankTwo_quarter_conjugation a b s t haa hab hss has hat hbs
  rw [hp, mul_zero, mul_zero, neg_zero, sub_eq_zero] at hb
  rw [hscale a s, hscale b t]
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    ← smul_sub] at hb ⊢
  have hc' : c * ((1 / 2 : ℂ) * c) = (1 / 2) * (1 / 2) := by
    rw [← mul_assoc, mul_comm c (1 / 2), mul_assoc, hc]
  rw [hb, hc']

/-- The alternating sum of two involutions satisfying the length-three braid
relation vanishes precisely when there is no simultaneous negative eigenvector.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem rankTwo_alternating_sum_eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s t : Module.End ℂ V) (hss : s * s = 1) (htt : t * t = 1)
    (hbraid : s * t * s = t * s * t) :
    1 - s - t + s * t + t * s - s * t * s = 0 ↔
      ∀ v : V, s v = -v → t v = -v → v = 0 := by
  let p : Module.End ℂ V := 1 - s - t + s * t + t * s - s * t * s
  change p = 0 ↔ _
  have hs : s * p = -p := by
    apply eq_neg_of_add_eq_zero_left
    calc
      s * p + p = (s * s - 1) * (-1 + t - t * s) := by dsimp [p]; noncomm_ring
      _ = 0 := by rw [hss, sub_self, zero_mul]
  have ht : t * p = -p := by
    apply eq_neg_of_add_eq_zero_left
    have h : t * (s * t * s) = s * t := by
      rw [hbraid, ← mul_assoc t (t * s), ← mul_assoc t t s, htt, one_mul]
    calc
      t * p + p = (t * t - 1) * (s - 1) + (t * s * t - s * t * s) +
          (s * t - t * (s * t * s)) := by dsimp [p]; noncomm_ring
      _ = 0 := by rw [htt, h, ← hbraid]; simp
  constructor
  · intro hz v hsv htv
    have hv : p v = (6 : ℂ) • v := by
      dsimp [p]
      simp only [hsv, htv, map_neg, neg_neg]
      module
    rw [hz, LinearMap.zero_apply, eq_comm] at hv
    exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
  · intro h
    ext v
    exact h (p v) (DFunLike.congr_fun hs v) (DFunLike.congr_fun ht v)

/-- For anticommuting Cartan operators and commuting Weyl-factor operators,
the compact double-bracket relation is equivalent to exclusion of the
simultaneous negative eigenspace.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_rankTwo_relation_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a b s t : Module.End ℂ V) (haa : a * a = -1) (hbb : b * b = -1)
    (hab : a * b = -(b * a)) (hss : s * s = 1) (htt : t * t = 1)
    (hbraid : s * t * s = t * s * t) (has : Commute a s) (hat : Commute a t)
    (hbs : Commute b s) :
    ⁅a * (2 * s - 1), ⁅a * (2 * s - 1), b * (2 * t - 1)⁆⁆ + 4 * (b * (2 * t - 1)) = 0 ↔
      ∀ v : V, s v = -v → t v = -v → v = 0 := by
  rw [petite_rankTwo_double_bracket a b s t haa hab hss has hat hbs,
    ← rankTwo_alternating_sum_eq_zero_iff s t hss htt hbraid]
  let p : Module.End ℂ V := 1 - s - t + s * t + t * s - s * t * s
  change b * (16 * p) = 0 ↔ p = 0
  constructor
  · intro h
    have hbinv : -b * b = 1 := by rw [neg_mul, hbb, neg_neg]
    have hp : 16 * p = 0 := by
      simpa only [← mul_assoc, hbinv, one_mul, mul_zero] using congrArg (fun x ↦ -b * x) h
    have hp' : (16 : ℂ) • p = 0 := by
      rw [Algebra.smul_def]
      simpa only [map_ofNat] using hp
    exact (smul_eq_zero.mp hp').resolve_left (by norm_num)
  · intro h
    rw [h, mul_zero, mul_zero]

/-- The bracket relation in the normalization of the compact root generators.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_compact_rankTwo_relation_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a b s t : Module.End ℂ V) (haa : a * a = -1) (hbb : b * b = -1)
    (hab : a * b = -(b * a)) (hss : s * s = 1) (htt : t * t = 1)
    (hbraid : s * t * s = t * s * t) (has : Commute a s) (hat : Commute a t)
    (hbs : Commute b s) :
    let x := a * (s - (1 / 2 : ℂ) • 1)
    let y := b * (t - (1 / 2 : ℂ) • 1)
    ⁅x, ⁅x, y⁆⁆ + y = 0 ↔ ∀ v : V, s v = -v → t v = -v → v = 0 := by
  intro x y
  have hscale (u v : Module.End ℂ V) :
      u * (2 * v - 1) = (2 : ℂ) • (u * (v - (1 / 2 : ℂ) • 1)) := by
    rw [← Algebra.mul_smul_comm, smul_sub, smul_smul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, two_smul, two_mul]
  have h := petite_rankTwo_relation_iff a b s t haa hbb hab hss htt hbraid has hat hbs
  rw [hscale, hscale] at h
  change (⁅(2 : ℂ) • x, ⁅(2 : ℂ) • x, (2 : ℂ) • y⁆⁆ + 4 * ((2 : ℂ) • y) = 0 ↔ _) at h
  have h4 : (4 : Module.End ℂ V) = algebraMap ℂ (Module.End ℂ V) 4 := by simp only [map_ofNat]
  rw [h4, ← Algebra.smul_def] at h
  simp only [lie_smul, smul_lie, smul_smul] at h
  norm_num at h
  rw [← smul_add, smul_eq_zero_iff_right (by norm_num : (8 : ℂ) ≠ 0)] at h
  exact h

private theorem commute_lTensor_rTensor {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (a : Module.End ℂ F) (s : Module.End ℂ E) :
    Commute (a.lTensor E) (s.rTensor F) := by
  show a.lTensor E * s.rTensor F = s.rTensor F * a.lTensor E
  apply TensorProduct.ext'
  intro e f
  simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

/-- On the tensor product, the adjacent-root compact relation is equivalent
to exclusion of the simultaneous negative eigenspace in the Weyl factor.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem petite_compact_rankTwo_tensor_relation_iff {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [Nontrivial F]
    (a b : Module.End ℂ F) (s t : Module.End ℂ E)
    (haa : a * a = -1) (hbb : b * b = -1) (hab : a * b = -(b * a))
    (hss : s * s = 1) (htt : t * t = 1) (hbraid : s * t * s = t * s * t) :
    let x := a.lTensor E * (s.rTensor F - (1 / 2 : ℂ) • 1)
    let y := b.lTensor E * (t.rTensor F - (1 / 2 : ℂ) • 1)
    ⁅x, ⁅x, y⁆⁆ + y = 0 ↔ ∀ v : E, s v = -v → t v = -v → v = 0 := by
  intro x y
  let A := a.lTensor E
  let B := b.lTensor E
  let S := s.rTensor F
  let T := t.rTensor F
  have hL1 : (1 : Module.End ℂ F).lTensor E = 1 := LinearMap.lTensor_id E F
  have hR1 : (1 : Module.End ℂ E).rTensor F = 1 := LinearMap.rTensor_id F E
  have hLiftSq (u : Module.End ℂ F) (hu : u * u = -1) : u.lTensor E * u.lTensor E = -1 := by
    rw [← LinearMap.lTensor_mul, hu, ← neg_one_smul ℂ (1 : Module.End ℂ F),
      LinearMap.lTensor_smul, hL1]
    exact neg_one_smul ℂ (1 : Module.End ℂ (E ⊗[ℂ] F))
  have hAB : A * B = -(B * A) := by
    change a.lTensor E * b.lTensor E = -(b.lTensor E * a.lTensor E)
    rw [← LinearMap.lTensor_mul, hab, ← neg_one_smul ℂ (b * a), LinearMap.lTensor_smul,
      LinearMap.lTensor_mul]
    exact neg_one_smul ℂ (b.lTensor E * a.lTensor E)
  have hS : S * S = 1 := by
    change s.rTensor F * s.rTensor F = 1
    rw [← LinearMap.rTensor_mul, hss, hR1]
  have hT : T * T = 1 := by
    change t.rTensor F * t.rTensor F = 1
    rw [← LinearMap.rTensor_mul, htt, hR1]
  have hST : S * T * S = T * S * T := by
    simpa only [LinearMap.rTensor_mul, S, T] using congrArg (LinearMap.rTensor F) hbraid
  have h := petite_compact_rankTwo_relation_iff A B S T (hLiftSq a haa) (hLiftSq b hbb) hAB hS hT hST
    (commute_lTensor_rTensor a s) (commute_lTensor_rTensor a t) (commute_lTensor_rTensor b s)
  change (⁅x, ⁅x, y⁆⁆ + y = 0 ↔ _) at h
  rw [h, ← rankTwo_alternating_sum_eq_zero_iff S T hS hT hST,
    ← rankTwo_alternating_sum_eq_zero_iff s t hss htt hbraid]
  let p : Module.End ℂ E := 1 - s - t + s * t + t * s - s * t * s
  have hsub (u v : Module.End ℂ E) : (u - v).rTensor F = u.rTensor F - v.rTensor F :=
    (LinearMap.rTensorHom F).map_sub u v
  have hp : p.rTensor F = 1 - S - T + S * T + T * S - S * T * S := by
    simp only [p, S, T, hsub, LinearMap.rTensor_add, hR1, LinearMap.rTensor_mul]
  rw [← hp]
  change p.rTensor F = 0 ↔ p = 0
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := exists_ne (0 : F)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hf
    let eval : E ⊗[ℂ] F →ₗ[ℂ] E :=
      (TensorProduct.rid ℂ E).toLinearMap.comp (TensorProduct.map LinearMap.id l)
    ext v
    change p v = 0
    have hv := congrArg (fun q : Module.End ℂ (E ⊗[ℂ] F) ↦ eval (q (v ⊗ₜ[ℂ] f))) hz
    simpa [eval, hl, LinearMap.rTensor_tmul] using hv
  · intro hz
    rw [hz, LinearMap.rTensor_zero]

end Langlands.RealCoveringGroups
