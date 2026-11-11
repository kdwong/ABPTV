import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralTraceSeparation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalInfinitesimalTrace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Real trace factorization with the full original centre

The source trace family has the original derived ideal as its exact
kernel. Real scalar actions on the entire centre and joint faithfulness
give the separating assertion. No central direction is removed.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Source traces separate the full original centre and identify the
original derived ideal as their common kernel; every target trace with
real central scalar action therefore has a real linear factorization.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_trace_factorization_of_central_scalars
    {L ι W : Type*} [LieRing L] [LieAlgebra ℝ L] [Finite ι]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)]
    (σ : ∀ i, L →ₗ⁅ℝ⁆ Module.End ℂ (V i))
    (τ : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (hsum : (LieAlgebra.center ℝ L).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = ⊤)
    (hfaith : ∀ X : L, (∀ i, σ i X = 0) → X = 0)
    (hσ : ∀ Z ∈ LieAlgebra.center ℝ L, ∀ i,
      ∃ r : ℝ, σ i Z = (r : ℂ) • (1 : Module.End ℂ (V i)))
    (hτ : ∀ Z ∈ LieAlgebra.center ℝ L,
      ∃ r : ℝ, τ Z = (r : ℂ) • (1 : Module.End ℂ W)) :
    ∃ Λ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ X : L,
      LinearMap.trace ℂ W (τ X) =
        (Λ (fun i ↦ (LinearMap.trace ℂ (V i) (σ i X)).re) : ℂ) := by
  let Z := (LieAlgebra.center ℝ L).toSubmodule
  let D := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  let T : L →ₗ[ℝ] (ι → ℝ) := LinearMap.pi (fun i ↦
    Complex.reCLM.toLinearMap.comp
      (((LinearMap.trace ℂ (V i)).restrictScalars ℝ).comp (σ i).toLinearMap))
  let f : L →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp
    (((LinearMap.trace ℂ W).restrictScalars ℝ).comp τ.toLinearMap)
  have hTD : D ≤ T.ker := by
    intro X hX
    apply funext
    intro i
    change (LinearMap.trace ℂ (V i) (σ i X)).re = 0
    rw [trace_eq_zero_of_mem_derivedSeries_one (σ i) X hX, Complex.zero_re]
  have hTZ : ∀ X ∈ Z, T X = 0 → X = 0 := by
    intro X hX hTX
    apply hfaith X
    intro i
    obtain ⟨r, hr⟩ := hσ X hX i
    have hi : (LinearMap.trace ℂ (V i) (σ i X)).re = 0 := congrFun hTX i
    rw [hr] at hi
    have heq : r * (Module.finrank ℂ (V i) : ℝ) = 0 := by
      simpa only [map_smul, LinearMap.trace_one, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] using hi
    have hdim : (Module.finrank ℂ (V i) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Module.finrank_pos (R := ℂ) (M := V i)))
    have hr0 : r = 0 := (mul_eq_zero.mp heq).resolve_right hdim
    rw [hr, hr0, Complex.ofReal_zero, zero_smul]
  have hker : T.ker = D :=
    ker_eq_of_vanishes_on_complement_and_separates Z D hsum T hTD hTZ
  have hfD : D ≤ f.ker := by
    intro X hX
    change (LinearMap.trace ℂ W (τ X)).re = 0
    rw [trace_eq_zero_of_mem_derivedSeries_one τ X hX, Complex.zero_re]
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_comp_eq_of_ker_le T f (hker ▸ hfD)
  have hreal (X : L) : ((LinearMap.trace ℂ W (τ X)).re : ℂ) =
      LinearMap.trace ℂ W (τ X) := by
    have hX : X ∈ Z ⊔ D := hsum.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, d, hd, hzd⟩ := Submodule.mem_sup.mp hX
    obtain ⟨r, hr⟩ := hτ z hz
    have htd : LinearMap.trace ℂ W (τ d) = 0 :=
      trace_eq_zero_of_mem_derivedSeries_one τ d hd
    have htz : LinearMap.trace ℂ W (τ z) =
        ((r * (Module.finrank ℂ W : ℝ) : ℝ) : ℂ) := by
      rw [hr, map_smul, LinearMap.trace_one]
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← hzd, map_add, map_add, htd, add_zero, htz, Complex.ofReal_re]
  refine ⟨Λ, ?_⟩
  intro X
  have hX : Λ (T X) = f X := congrArg (fun A : L →ₗ[ℝ] ℝ ↦ A X) hΛ
  calc
    LinearMap.trace ℂ W (τ X) = ((LinearMap.trace ℂ W (τ X)).re : ℂ) := (hreal X).symm
    _ = (Λ (T X) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hX.symm
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The original matrix traces have the same full-centre factorization,
by the existing matrix-to-endomorphism and trace comparison theorems.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_matrix_trace_factorization_of_central_scalars
    {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [Finite ι]
    (n : ι → ℕ) (m : ℕ) (hn : ∀ i, 0 < n i)
    (σ : ∀ i, L →ₗ⁅ℝ⁆ Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (τ : L →ₗ⁅ℝ⁆ Matrix (Fin m) (Fin m) ℂ)
    (hsum : (LieAlgebra.center ℝ L).toSubmodule ⊔
      (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = ⊤)
    (hfaith : ∀ X : L, (∀ i, σ i X = 0) → X = 0)
    (hσ : ∀ Z ∈ LieAlgebra.center ℝ L, ∀ i,
      ∃ r : ℝ, σ i Z = (r : ℂ) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℂ))
    (hτ : ∀ Z ∈ LieAlgebra.center ℝ L,
      ∃ r : ℝ, τ Z = (r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    ∃ Λ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ X : L,
      Matrix.trace (τ X) = (Λ (fun i ↦ (Matrix.trace (σ i X)).re) : ℂ) := by
  let (i : ι) : NeZero (n i) := ⟨Nat.ne_of_gt (hn i)⟩
  let V (i : ι) := Fin (n i) → ℂ
  let W := Fin m → ℂ
  let e (i : ι) : Matrix (Fin (n i)) (Fin (n i)) ℂ ≃ₐ[ℂ] Module.End ℂ (V i) :=
    Matrix.toLinAlgEquiv'
  let eW : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] Module.End ℂ W := Matrix.toLinAlgEquiv'
  let σ' (i : ι) : L →ₗ⁅ℝ⁆ Module.End ℂ (V i) :=
    ((e i).toAlgHom.restrictScalars ℝ).toLieHom.comp (σ i)
  let τ' : L →ₗ⁅ℝ⁆ Module.End ℂ W :=
    (eW.toAlgHom.restrictScalars ℝ).toLieHom.comp τ
  have hfaith' (X : L) (hX : ∀ i, σ' i X = 0) : X = 0 := by
    apply hfaith X
    intro i
    apply (e i).injective
    exact (hX i).trans (map_zero (e i)).symm
  have hσ' (Z : L) (hZ : Z ∈ LieAlgebra.center ℝ L) (i : ι) :
      ∃ r : ℝ, σ' i Z = (r : ℂ) • (1 : Module.End ℂ (V i)) := by
    obtain ⟨r, hr⟩ := hσ Z hZ i
    refine ⟨r, ?_⟩
    change e i (σ i Z) = _
    rw [hr, map_smul, map_one]
  have hτ' (Z : L) (hZ : Z ∈ LieAlgebra.center ℝ L) :
      ∃ r : ℝ, τ' Z = (r : ℂ) • (1 : Module.End ℂ W) := by
    obtain ⟨r, hr⟩ := hτ Z hZ
    refine ⟨r, ?_⟩
    change eW (τ Z) = _
    rw [hr, map_smul, map_one]
  obtain ⟨Λ, hΛ⟩ := exists_real_trace_factorization_of_central_scalars
    V σ' τ' hsum hfaith' hσ' hτ'
  refine ⟨Λ, ?_⟩
  intro X
  have h := hΛ X
  change LinearMap.trace ℂ W (Matrix.toLin' (τ X)) =
    (Λ (fun i ↦ (LinearMap.trace ℂ (V i) (Matrix.toLin' (σ i X))).re) : ℂ) at h
  simpa only [V, W, Matrix.trace_toLin'_eq] using h

end Langlands.RealCoveringGroups
