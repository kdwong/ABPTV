import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import Mathlib.Tactic.Group

/-! # Radial pairings and derivatives of powers in a Lie group -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The exponential is smooth in its Lie-algebra argument.

Blueprint: unitary_shimura.radial_lie_exponential_differential
-/
theorem contMDiff_lieGroupExp [FiniteDimensional ℝ E] :
    ContMDiff 𝓘(ℝ, E) I ∞ (fun X : E ↦ lieGroupExp (I := I) (G := G) X) := by
  let e := LieGroups.lieAlgebraModelEquiv (I := I) (G := G)
  let L : E →L[ℝ] E := e.toContinuousLinearMap
  have h := (LieGroups.lieExp_contMDiff_model (I := I) (G := G)).comp
    L.contMDiff
  change ContMDiff 𝓘(ℝ, E) I ∞ (fun X : E ↦ LieGroups.lieExp (e.symm (e X))) at h
  have he : (fun X : E ↦ LieGroups.lieExp (e.symm (e X))) =
      (fun X : E ↦ lieGroupExp (I := I) (G := G) X) := by
    funext X
    exact (congrArg LieGroups.lieExp (e.symm_apply_apply X)).trans
      (lieGroupExp_eq_lieExp (I := I) (G := G) X).symm
  exact he ▸ h

/-- Natural multiples exponentiate to powers.

Blueprint: unitary_shimura.radial_lie_exponential_differential
-/
theorem lieGroupExp_natCast_smul (X : 𝔤) (n : ℕ) :
    lieGroupExp (I := I) ((n : ℝ) • X) = (lieGroupExp (I := I) X) ^ n := by
  simpa only [lieGroupExp_eq_lieExp, Int.cast_natCast, zpow_natCast] using
    LieGroups.lieExp_int_smul X (n : ℤ)

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [BoundarylessManifold I G] [T2Space G] in
private theorem mfderiv_conj_curve_at_zero (c : ℝ → G) (hc : ContMDiff IR I ∞ c)
    (h0 : c 0 = 1) (g : G) :
    @Eq E (mfderiv IR I (fun t ↦ (MulAut.conj g) (c t)) 0 (1 : ℝ))
      (LieGroups.lieAdjoint (I := I) g (mfderiv IR I c 0 (1 : ℝ))) :=
  mfderiv_comp_apply_of_eq (0 : ℝ)
    ((LieGroups.contMDiff_conjugation (I := I) g).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) h0 (1 : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint action of an exponential line fixes its generator.

Blueprint: unitary_shimura.radial_lie_exponential_differential
-/
theorem lieAdjoint_lieGroupExp_smul_self (X : 𝔤) (s : ℝ) :
    LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (s • X)) X = X := by
  let c (t : ℝ) := lieGroupExp (I := I) (t • X)
  have hc : ContMDiff IR I ∞ c := contMDiff_lieGroupExp_smul X
  have h0 : c 0 = 1 := by simp [c, lieGroupExp_zero]
  have hcomm (t : ℝ) : Commute (c s) (c t) := by
    change c s * c t = c t * c s
    dsimp only [c]
    rw [← lieGroupExp_smul_add, ← lieGroupExp_smul_add, add_comm s t]
  have he : (fun t ↦ (MulAut.conj (c s)) (c t)) = c := by
    funext t
    rw [MulAut.conj_apply, (hcomm t).eq, mul_inv_cancel_right]
  have hd := mfderiv_conj_curve_at_zero c hc h0 (c s)
  rw [he] at hd
  have hz : @Eq E (mfderiv IR I c 0 (1 : ℝ)) X := mfderiv_lieGroupExp_smul_zero X
  change @Eq E (LieGroups.lieAdjoint (I := I) (c s) X) X
  exact (congrArg (fun v : E ↦ (LieGroups.lieAdjoint (I := I) (c s) v : E)) hz.symm).trans
    (hd.symm.trans hz)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
omit [CompleteSpace E] [BoundarylessManifold I G] [T2Space G] in
/-- Pairing the left-translated derivative of a power with an adjoint-fixed
vector gives the power multiplied by the original pairing.

Blueprint: unitary_shimura.radial_lie_exponential_differential
-/
theorem pairing_mfderiv_left_translate_pow (B : LinearMap.BilinForm ℝ 𝔤)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (c : ℝ → G) (hc : ContMDiff IR I ∞ c) (g : G) (h0 : c 0 = g)
    (X : 𝔤) (hX : LieGroups.lieAdjoint (I := I) g⁻¹ X = X) (n : ℕ) :
    B X (mfderiv IR I (fun t ↦ (g ^ n)⁻¹ * c t ^ n) 0 (1 : ℝ)) =
      (n : ℝ) * B X (mfderiv IR I (fun t ↦ g⁻¹ * c t) 0 (1 : ℝ)) := by
  let r (m : ℕ) (t : ℝ) := (g ^ m)⁻¹ * c t ^ m
  let D (m : ℕ) : E := mfderiv IR I (r m) 0 (1 : ℝ)
  have hr (m : ℕ) : ContMDiff IR I ∞ (r m) :=
    contMDiff_const.mul ((contMDiff_pow (I := I) (n := ∞) m).comp hc)
  have hz (m : ℕ) : r m 0 = 1 := by
    change (g ^ m)⁻¹ * c 0 ^ m = 1
    rw [h0, inv_mul_cancel]
  have hp (m : ℕ) :
      r (m + 1) = fun t ↦ (MulAut.conj g⁻¹) (r m t) * r 1 t := by
    funext t
    simp only [r, pow_succ, mul_inv_rev, MulAut.conj_apply, inv_inv]
    group
  have hstep (m : ℕ) : D (m + 1) =
      (fun v w : E ↦ v + w) (LieGroups.lieAdjoint (I := I) g⁻¹ (D m)) (D 1) := by
    have hs : ContMDiff IR I ∞ (fun t ↦ (MulAut.conj g⁻¹) (r m t)) :=
      (LieGroups.contMDiff_conjugation (I := I) g⁻¹).comp (hr m)
    have hs0 : (MulAut.conj g⁻¹) (r m 0) = 1 := by rw [hz, map_one]
    have h := mfderiv_mul_at_zero_apply hs (hr 1) hs0 (hz 1) (1 : ℝ)
    have hconj := mfderiv_conj_curve_at_zero (r m) (hr m) (hz m) g⁻¹
    change @Eq E (mfderiv IR I (r (m + 1)) 0 (1 : ℝ)) _
    rw [hp]
    exact h.trans (congrArg (fun v : E ↦ v + D 1) hconj)
  have hpair (Y : 𝔤) : B X (LieGroups.lieAdjoint (I := I) g⁻¹ Y) = B X Y := by
    simpa only [hX] using hB g⁻¹ X Y
  have hpow : B X (D n) = (n : ℝ) * B X (D 1) := by
    induction n with
    | zero =>
      have hd : D 0 = 0 := by
        change @Eq E (mfderiv IR I (r 0) 0 (1 : ℝ)) 0
        have he : r 0 = fun _ ↦ (1 : G) := by funext t; simp [r]
        rw [he]
        exact congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ))
          (hasMFDerivAt_const (I := IR) (I' := I) (1 : G) (0 : ℝ)).mfderiv
      rw [hd, map_zero, Nat.cast_zero, zero_mul]
    | succ m ih =>
      rw [hstep, map_add, hpair, ih, Nat.cast_succ, add_mul, one_mul]
  have h1 : r 1 = fun t ↦ g⁻¹ * c t := by funext t; simp only [r, pow_one]
  change B X (mfderiv IR I (r n) 0 (1 : ℝ)) =
    (n : ℝ) * B X (mfderiv IR I (r 1) 0 (1 : ℝ)) at hpow
  rwa [h1] at hpow

end Langlands.RealCoveringGroups
