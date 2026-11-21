import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Imaginary weights of simultaneous rotations in an external tensor

The home node is `unitary_shimura.orthogonal_rank_one_rotations`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

local instance simultaneousTensorRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance simultaneousTensorScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private theorem pureTensor_ne_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[ℂ] w ≠ 0 := by
  let b := Module.finBasis ℂ W
  obtain ⟨j, hj⟩ : ∃ j, b.repr w j ≠ 0 := by
    by_contra! h
    apply hw
    apply b.repr.injective
    ext j
    simpa using h j
  let e := TensorProduct.equivFinsuppOfBasisRight (M := V) b
  intro h
  have h' := congrArg (fun p ↦ e p j) h
  have hzero : b.repr w j • v = 0 := by
    simpa [e, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] using h'
  exact hv ((smul_eq_zero.mp hzero).resolve_left hj)

section Product

variable {E F X Y K L V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
    [Group K] [TopologicalSpace K] [ChartedSpace X K]
    [Group L] [TopologicalSpace L] [ChartedSpace Y L]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Two factor eigenvalues give the corresponding weighted sum for
the simultaneous rotation in the external tensor product.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem externalTensor_hasEigenvalue_scaled_rotations
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ℝ → K) (η : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) J ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (hγmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hηmul : ∀ s t, η (s + t) = η s * η t)
    (c d : ℝ) {a b : ℂ}
    (ha : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ₀)).HasEigenvalue a)
    (hb : (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator η hη₀)).HasEigenvalue b) :
    let π := Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))
    let ξ : ℝ → K × L := fun t ↦ (γ (c * t), η (d * t))
    let hξ₀ : ξ 0 = 1 := Prod.ext (by simp [ξ, hγ₀]) (by simp [ξ, hη₀])
    (imaginaryFiniteRepresentationDifferential inferInstance π hπ
      (rootCompactGenerator ξ hξ₀)).HasEigenvalue ((c : ℂ) * a + (d : ℂ) * b) := by
  classical
  intro π ξ hξ₀
  obtain ⟨v, hv, hv₀⟩ := ha.exists_hasEigenvector
  obtain ⟨w, hw, hw₀⟩ := hb.exists_hasEigenvector
  have hvD := Module.End.mem_eigenspace_iff.mp hv
  have hwD := Module.End.mem_eigenspace_iff.mp hw
  rw [imaginaryFiniteRepresentationDifferential_apply] at hvD hwD
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hv' : finiteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ₀) v = (-Complex.I * a) • v := by
    simpa only [finiteRepresentationDifferential_apply, smul_smul, hI, one_smul] using
      congrArg (fun u : V ↦ -Complex.I • u) hvD
  have hw' : finiteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator η hη₀) w = (-Complex.I * b) • w := by
    simpa only [finiteRepresentationDifferential_apply, smul_smul, hI, one_smul] using
      congrArg (fun u : W ↦ -Complex.I • u) hwD
  let u := v ⊗ₜ[ℂ] w
  let q : ℂ := (c : ℂ) * a + (d : ℂ) * b
  have horbit (t : ℝ) : π (ξ t) u = Complex.exp ((-Complex.I * q) * (t : ℂ)) • u := by
    change TensorProduct.map (ρ (γ (c*t))) (σ (η (d*t))) (v ⊗ₜ[ℂ] w) = _
    rw [TensorProduct.map_tmul,
      oneParameter_apply_of_eigenvector inferInstance ρ hρ γ hγ hγ₀ hγmul v _ hv',
      oneParameter_apply_of_eigenvector inferInstance σ hσ η hη hη₀ hηmul w _ hw',
      TensorProduct.smul_tmul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    dsimp [q]
    ring
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ c*t) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ d*t) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hξ : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ ξ := (hγ.comp hc).prodMk (hη.comp hd)
  let e := (Module.finBasis ℂ (V ⊗[ℂ] W)).equivFun
  let Z := rootCompactGenerator (I := I.prod J) ξ hξ₀
  have hder := orbit_hasDerivAt_zero inferInstance π hπ e ξ hξ hξ₀ u
  have hfun : (fun t ↦ e (π (ξ t) u)) =
      fun t : ℝ ↦ Complex.exp ((-Complex.I * q) * (t : ℂ)) • e u := by
    funext t
    rw [horbit, map_smul]
  rw [hfun] at hder
  have hcoe : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((-Complex.I * q) * (t : ℂ)))
      (-Complex.I * q) 0 := by
    simpa using ((hcoe.const_mul (-Complex.I * q)).cexp)
  have hD : finiteOrbitDerivative inferInstance π u Z = (-Complex.I * q) • u := by
    apply e.injective
    rw [map_smul]
    exact hder.unique (hexp.smul_const (e u))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := u)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, pureTensor_ne_zero hv₀ hw₀⟩
  rw [imaginaryFiniteRepresentationDifferential_apply, hD, smul_smul]
  congr 1
  calc
    Complex.I * (-Complex.I * q) = (-Complex.I * Complex.I) * q := by ring
    _ = q := by rw [hI, one_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- If the simultaneous rotations in both relative orientations
have level at most two, the sum of the absolute integral weights
of any pair of factor eigenvectors is at most two.

Blueprint: unitary_shimura.orthogonal_rank_one_rotations
-/
theorem externalTensor_absIntegerWeights_le_two_of_long_rotations
    (ρ : Representation ℂ K V) (σ : Representation ℂ L W)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
    (hσ : IsSmoothFiniteRepresentation (I := J) inferInstance σ)
    (hπ : IsSmoothFiniteRepresentation (I := I.prod J) inferInstance
      (Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))))
    (γ : ℝ → K) (η : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hη : ContMDiff 𝓘(ℝ, ℝ) J ∞ η)
    (hγ₀ : γ 0 = 1) (hη₀ : η 0 = 1)
    (hγmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hηmul : ∀ s t, η (s + t) = η s * η t)
    (hlevel : ∀ (d : ℝ), d = 1 ∨ d = -1 →
      let π := Representation.tprod (ρ.comp (MonoidHom.fst K L)) (σ.comp (MonoidHom.snd K L))
      let ξ : ℝ → K × L := fun t ↦ (γ t, η (d * t))
      let hξ₀ : ξ 0 = 1 := Prod.ext hγ₀ (by simp [ξ, hη₀])
      ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance π hπ
        (rootCompactGenerator ξ hξ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    {a b : ℤ}
    (ha : (imaginaryFiniteRepresentationDifferential inferInstance ρ hρ
      (rootCompactGenerator γ hγ₀)).HasEigenvalue (a : ℂ))
    (hb : (imaginaryFiniteRepresentationDifferential inferInstance σ hσ
      (rootCompactGenerator η hη₀)).HasEigenvalue (b : ℂ)) :
    |a| + |b| ≤ 2 := by
  have hpos := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ η hγ hη hγ₀ hη₀
    hγmul hηmul 1 1 ha hb
  have hneg := externalTensor_hasEigenvalue_scaled_rotations ρ σ hρ hσ hπ γ η hγ hη hγ₀ hη₀
    hγmul hηmul 1 (-1) ha hb
  have hsum : ‖((a + b : ℤ) : ℂ)‖ ≤ 2 := by
    apply hlevel 1 (Or.inl rfl)
    simpa only [Complex.ofReal_one, one_mul, Int.cast_add] using hpos
  have hsub : ‖((a - b : ℤ) : ℂ)‖ ≤ 2 := by
    apply hlevel (-1) (Or.inr rfl)
    simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, Int.cast_sub,
      sub_eq_add_neg, Int.cast_add, Int.cast_neg] using hneg
  rw [Complex.norm_intCast] at hsum hsub
  have hadd : |a + b| ≤ 2 := by exact_mod_cast hsum
  have hdiff : |a - b| ≤ 2 := by exact_mod_cast hsub
  rw [abs_le] at hadd hdiff
  rcases le_or_gt 0 a with ha' | ha' <;> rcases le_or_gt 0 b with hb' | hb'
  all_goals simp only [abs_of_nonneg, abs_of_neg, *] <;> omega

end Product

end Langlands.RealCoveringGroups
