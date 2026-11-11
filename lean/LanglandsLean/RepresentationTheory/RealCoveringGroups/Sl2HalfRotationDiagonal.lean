import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2RepresentationPeriod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NoncommRing

/-!
# Half-rotation and diagonal exponentials in rank-one representations

The home node is `unitary_shimura.sl2_half_rotation_diagonal`, in
`RepresentationTheory.RealCoveringGroups`. This is a standard linear
representation argument underlying the diagonal comparison preceding
ABPTV (4.7) and its evaluation at minus one, p. 711. It is not a
separately numbered result of the paper.

The original real generators and the existing complex endomorphism
algebra are used. Exponential conjugation rotates H into minus i times J.
The existing Cartan eigenspace decomposition and the two-unit weight shifts
show that exp(i pi H) commutes with this conjugating operator. The
half-rotation identity follows from exponential semiconjugacy. The zero
representation is included. No parity, period, irreducibility or
algebraic rank-one homomorphism is an input.

## Conversion glossary

`LinearMap.toContinuousLinearMap` is the existing finite-dimensional
conversion of the same endomorphism. Its underlying map does not change.
Real and rational scalar restrictions on the continuous-endomorphism
algebra are the canonical Mathlib restrictions, local to the proof.
They permit real differentiation and the existing exponential
semiconjugacy theorem. No alternative representation space, Lie bracket,
cocharacter or group exponential is introduced.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem exp_mul_eq_rotation_mul_exp
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a h k : A) (hah : a * h - h * a = k) (hak : a * k - k * a = -h) (t : ℝ) :
    NormedSpace.exp (t • a) * h =
      (Real.cos t • h + Real.sin t • k) * NormedSpace.exp (t • a) := by
  let c : ℝ → A := fun s ↦ Real.cos s • h + Real.sin s • k
  have hcomm (s : ℝ) : a * c s - c s * a = -Real.sin s • h + Real.cos s • k := by
    calc
      _ = Real.cos s • (a * h - h * a) + Real.sin s • (a * k - k * a) := by
        simp only [c, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
        abel
      _ = _ := by rw [hah, hak]; module
  have hd (s : ℝ) : HasDerivAt
      (fun u ↦ NormedSpace.exp (u • (-a)) * c u * NormedSpace.exp (u • a)) 0 s := by
    have hc : HasDerivAt c (-Real.sin s • h + Real.cos s • k) s :=
      ((Real.hasDerivAt_cos s).smul_const h).add ((Real.hasDerivAt_sin s).smul_const k)
    have hp := ((hasDerivAt_exp_smul_const (-a) s).mul hc).mul
      (hasDerivAt_exp_smul_const' a s)
    change HasDerivAt
      (((fun u ↦ NormedSpace.exp (u • (-a))) * c) * (fun u ↦ NormedSpace.exp (u • a))) 0 s
    convert hp using 1
    dsimp only [Pi.mul_apply]
    rw [← hcomm s]
    noncomm_ring
  have hz := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have heq : NormedSpace.exp (t • (-a)) * c t * NormedSpace.exp (t • a) = h := by
    simpa [c] using hz
  have hinv : NormedSpace.exp (t • a) * NormedSpace.exp (t • (-a)) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (t • a)).neg_right
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _),
      add_neg_cancel, NormedSpace.exp_zero]
  have ht := congrArg (fun x : A ↦ NormedSpace.exp (t • a) * x) heq
  simp only [← mul_assoc, hinv, one_mul] at ht
  exact ht.symm


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem commute_exp_smul_of_eigenspace_shift
    (h e : Module.End ℂ V) (c d : ℂ)
    (hspan : (⨆ μ : ℂ, Module.End.eigenspace h μ) = ⊤)
    (hshift : ∀ (μ : ℂ) (v : V), v ∈ Module.End.eigenspace h μ →
      e v ∈ Module.End.eigenspace h (μ + d))
    (hperiod : Complex.exp (c * d) = 1) :
    Commute (NormedSpace.exp (c • LinearMap.toContinuousLinearMap h))
      (LinearMap.toContinuousLinearMap e) := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let P := NormedSpace.exp (c • LinearMap.toContinuousLinearMap h)
  have hker : (⨆ μ : ℂ, Module.End.eigenspace h μ) ≤
      LinearMap.ker (P.toLinearMap.comp e - e.comp P.toLinearMap) := by
    refine iSup_le fun μ v hv ↦ ?_
    have hev := hshift μ v hv
    rw [Module.End.mem_eigenspace_iff] at hv hev
    have hvB : (c • LinearMap.toContinuousLinearMap h) v = (c * μ) • v := by
      change c • h v = _
      rw [hv, smul_smul]
    have hevB : (c • LinearMap.toContinuousLinearMap h) (e v) = (c * (μ + d)) • e v := by
      change c • h (e v) = _
      rw [hev, smul_smul]
    have hPv : P v = Complex.exp (c * μ) • v := exp_apply_of_eigenvector _ _ _ hvB
    have hPev : P (e v) = Complex.exp (c * (μ + d)) • e v :=
      exp_apply_of_eigenvector _ _ _ hevB
    have hexp : Complex.exp (c * (μ + d)) = Complex.exp (c * μ) := by
      rw [mul_add, Complex.exp_add, hperiod, mul_one]
    change P (e v) - e (P v) = 0
    rw [hPev, hPv, map_smul, hexp, sub_self]
  rw [hspan, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at hker
  change P * LinearMap.toContinuousLinearMap e = LinearMap.toContinuousLinearMap e * P
  ext v
  exact LinearMap.congr_fun hker v


attribute [local instance] LieRing.ofAssociativeRing

private theorem sl2_rotation_lie_relations {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h e f : L) (hef : ⁅e, f⁆ = h)
    (hhe : ⁅h, e⁆ = (2 : ℂ) • e) (hhf : ⁅h, f⁆ = -((2 : ℂ) • f)) :
    ⁅(Complex.I / 2) • (e + f), h⁆ = (-Complex.I) • (e - f) ∧
      ⁅(Complex.I / 2) • (e + f), (-Complex.I) • (e - f)⁆ = -h := by
  have heh : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, hhe]
  have hfh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hhf, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  constructor
  · simp only [smul_lie, add_lie, heh, hfh]
    norm_num [smul_smul]
    module
  · simp only [smul_lie, lie_smul, add_lie, lie_sub, lie_self, hef, hfe]
    have hi : (-Complex.I) * (Complex.I / 2) = (1 / 2 : ℂ) := by
      ring_nf
      norm_num [Complex.I_sq]
    simp only [zero_add, add_zero, smul_sub, smul_neg, smul_smul, hi]
    module

/-- The rank-one commutator relations force the half-rotation exponential to equal the imaginary
diagonal exponential in every finite-dimensional complex representation space.

Blueprint: unitary_shimura.sl2_half_rotation_diagonal
-/
theorem exp_pi_sub_eq_exp_pi_I_smul (h e f : Module.End ℂ V)
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℂ) • e)
    (hhf : ⁅h, f⁆ = -((2 : ℂ) • f)) :
    NormedSpace.exp ((Real.pi : ℂ) • LinearMap.toContinuousLinearMap (e - f)) =
      NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • LinearMap.toContinuousLinearMap h) := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  by_cases hh : h = 0
  · have he2 : (2 : ℂ) • e = 0 := by simpa [hh] using hhe.symm
    have he : e = 0 := (smul_eq_zero.mp he2).resolve_left (by norm_num)
    have hf2 : (2 : ℂ) • f = 0 := by simpa [hh] using hhf.symm
    have hf : f = 0 := (smul_eq_zero.mp hf2).resolve_left (by norm_num)
    simp [hh, he, hf]
  have ht : IsSl2Triple h e f :=
    ⟨hh, hef, by simpa only [two_smul] using hhe,
      by simpa only [two_smul] using hhf⟩
  have hspan : (⨆ μ : ℂ, Module.End.eigenspace h μ) = ⊤ := by
    exact TauCeti.iSup_eigenspace_toEnd_eq_top (K := ℂ) (L := Module.End ℂ V) (M := V) ht
  let c : ℂ := (Real.pi : ℂ) * Complex.I
  let P : V →L[ℂ] V := NormedSpace.exp (c • LinearMap.toContinuousLinearMap h)
  have hplus : Complex.exp (c * 2) = 1 := by
    change Complex.exp (((Real.pi : ℂ) * Complex.I) * 2) = 1
    calc
      Complex.exp (((Real.pi : ℂ) * Complex.I) * 2) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by congr 1; ring
      _ = 1 := Complex.exp_two_pi_mul_I
  have hminus : Complex.exp (c * (-2)) = 1 := by
    rw [mul_neg, Complex.exp_neg, hplus, inv_one]
  have hPe : Commute P (LinearMap.toContinuousLinearMap e) := by
    apply commute_exp_smul_of_eigenspace_shift h e c 2 hspan _ hplus
    intro μ v hv
    exact TauCeti.lie_mem_eigenspace_add_two
      (K := ℂ) (L := Module.End ℂ V) (M := V) (μ := μ) (v := v) ht hv
  have hPf : Commute P (LinearMap.toContinuousLinearMap f) := by
    apply commute_exp_smul_of_eigenspace_shift h f c (-2) hspan _ hminus
    intro μ v hv
    have hz : f v ∈ Module.End.eigenspace h (μ - 2) :=
      TauCeti.lie_mem_eigenspace_sub_two
        (K := ℂ) (L := Module.End ℂ V) (M := V) (μ := μ) (v := v) ht hv
    simpa only [sub_eq_add_neg] using hz
  let : NormedAlgebra ℝ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℝ ℂ _
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let a : V →L[ℂ] V := (Complex.I / 2) •
    (LinearMap.toContinuousLinearMap e + LinearMap.toContinuousLinearMap f)
  let k : V →L[ℂ] V := (-Complex.I) •
    (LinearMap.toContinuousLinearMap e - LinearMap.toContinuousLinearMap f)
  obtain ⟨hlH, hlK⟩ := sl2_rotation_lie_relations h e f hef hhe hhf
  have haH : a * LinearMap.toContinuousLinearMap h -
      LinearMap.toContinuousLinearMap h * a = k := by
    ext v
    exact LinearMap.congr_fun hlH v
  have haK : a * k - k * a = -LinearMap.toContinuousLinearMap h := by
    ext v
    exact LinearMap.congr_fun hlK v
  let S : V →L[ℂ] V := NormedSpace.exp ((Real.pi / 2) • a)
  have hSH : S * LinearMap.toContinuousLinearMap h = k * S := by
    simpa only [Real.cos_pi_div_two, zero_smul, Real.sin_pi_div_two, one_smul, zero_add]
      using exp_mul_eq_rotation_mul_exp a (LinearMap.toContinuousLinearMap h) k haH haK
        (Real.pi / 2)
  have hPa : Commute P a := (hPe.add_right hPf).smul_right (Complex.I / 2)
  have hPS : Commute P S := (hPa.smul_right (Real.pi / 2)).exp_right
  have hscale : SemiconjBy S (c • LinearMap.toContinuousLinearMap h) (c • k) := by
    change S * (c • LinearMap.toContinuousLinearMap h) = (c • k) * S
    rw [mul_smul_comm, smul_mul_assoc, hSH]
  have hck : c • k = (Real.pi : ℂ) • LinearMap.toContinuousLinearMap (e - f) := by
    have hc : c * (-Complex.I) = (Real.pi : ℂ) := by
      dsimp [c]
      simp [mul_assoc]
    dsimp only [k]
    rw [smul_smul, hc]
    rfl
  have hSP := hscale.exp_right
  change S * P = NormedSpace.exp (c • k) * S at hSP
  rw [hck] at hSP
  have hprod : P * S =
      NormedSpace.exp ((Real.pi : ℂ) • LinearMap.toContinuousLinearMap (e - f)) * S :=
    hPS.eq.trans hSP
  have hinv : S * NormedSpace.exp (-((Real.pi / 2) • a)) = 1 := by
    dsimp only [S]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl ((Real.pi / 2) • a)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hout := congrArg
    (fun T : V →L[ℂ] V ↦ T * NormedSpace.exp (-((Real.pi / 2) • a))) hprod
  simpa only [mul_assoc, hinv, mul_one] using hout.symm

/-- Every finite-dimensional complex representation of the original real matrix sl2 sends the
half-rotation and imaginary diagonal generators to the same exponential.

Blueprint: unitary_shimura.sl2_half_rotation_diagonal
-/
theorem exp_pi_sl2_compactGenerator_eq_exp_pi_I_sl2H
    (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Module.End ℂ V) :
    NormedSpace.exp ((Real.pi : ℂ) •
      LinearMap.toContinuousLinearMap (ρ sl2CompactGenerator)) =
      NormedSpace.exp (((Real.pi : ℂ) * Complex.I) •
        LinearMap.toContinuousLinearMap (ρ sl2H)) := by
  have hef : ⁅ρ sl2E, ρ sl2F⁆ = ρ sl2H := by
    rw [← ρ.map_lie, sl2_isSl2Triple.lie_e_f]
  have hhe : ⁅ρ sl2H, ρ sl2E⁆ = (2 : ℂ) • ρ sl2E := by
    rw [← ρ.map_lie, sl2_isSl2Triple.lie_h_e_nsmul, map_nsmul]
    simp only [two_smul]
  have hhf : ⁅ρ sl2H, ρ sl2F⁆ = -((2 : ℂ) • ρ sl2F) := by
    rw [← ρ.map_lie, sl2_isSl2Triple.lie_h_f_nsmul, map_neg, map_nsmul]
    simp only [two_smul]
  simpa only [sl2CompactGenerator, map_sub] using
    exp_pi_sub_eq_exp_pi_I_smul (ρ sl2H) (ρ sl2E) (ρ sl2F) hef hhe hhf

end Langlands.RealCoveringGroups
