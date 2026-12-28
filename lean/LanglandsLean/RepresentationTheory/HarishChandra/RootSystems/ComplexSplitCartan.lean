import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces

/-!
# Normalized conjugate root triples and Cartan root lengths

The home entry is `unitary_shimura.highest_weight_spectral_comparison`.
The scalar-extension and real-descent results are in `ComplexCartanRootSpaces`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Suppose the complexified Cartan involution acts by the scalar $-s$ on the
root space, with $s = 1$ or $s = -1$. One can normalize a root vector so that
its bracket with $s$ times its conjugate is the canonical coroot.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_normalized_conjugate_root_triple_of_sign
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hroot : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = (-s) • z) :
    ∃ u v Z : L, θ u = (-s) • u ∧ θ v = (-s) • v ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z ∧
      IsSl2Triple (Complex.I ⊗ₜ[ℝ] Z)
        ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
        ((s : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v)) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ) ∧
      ((s : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v)) ∈
        rootSpace (complexifiedLieSubalgebra b) (-(β.1 : _ → ℂ)) := by
  let C := ℂ ⊗[ℝ] L
  let a := complexifiedLieSubalgebra b
  let B := killingForm ℝ L
  let Bc := killingForm ℂ C
  have hβ : β.1.IsNonZero := a.isNonZero_coe_root β
  obtain ⟨e, he, he0⟩ := β.1.exists_ne_zero
  let u := complexificationPart Complex.reLm e
  let v := complexificationPart Complex.imLm e
  have heParts : e = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := complexification_eq_parts e
  let zbar := (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v
  let f := (s : ℂ) • zbar
  have hθe := hroot e he
  rw [heParts] at hθe
  simp only [map_add, complexificationLieEquiv_tmul] at hθe
  have hu : θ u = (-s) • u := by
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.reLm) hθe
  have hv : θ v = (-s) • v := by
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.imLm) hθe
  have hpos (x : L) (hx : θ x = (-s) • x) (hx0 : x ≠ 0) : 0 < s * B x x := by
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact hθ.killingForm_pos (Module.End.mem_eigenspace_iff.mpr hx) hx0
    · rw [neg_one_mul]
      exact neg_pos.mpr (hθ.killingForm_neg
        (Module.End.mem_eigenspace_iff.mpr (by simpa using hx)) hx0)
  have hnonneg (x : L) (hx : θ x = (-s) • x) : 0 ≤ s * B x x := by
    by_cases h0 : x = 0
    · simp [h0]
    · exact (hpos x hx h0).le
  let S := s * B u u + s * B v v
  have hS : 0 < S := by
    by_cases h0 : u = 0
    · have hv0 : v ≠ 0 := by
        intro hv0
        apply he0
        simp [heParts, h0, hv0]
      exact add_pos_of_nonneg_of_pos (hnonneg u hu) (hpos v hv hv0)
    · exact add_pos_of_pos_of_nonneg (hpos u hu h0) (hnonneg v hv)
  have hImag (t : b) (ht : (1 : ℂ) ⊗ₜ[ℝ] (t : L) ∈ a) :
      (β.1 ⟨_, ht⟩).re = 0 := by
    let z : a := ⟨_, ht⟩
    let q := β.1 z
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace he z
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : L), e⁆ = q • e at h
    rw [heParts] at h
    have hpart (p : ℂ →ₗ[ℝ] ℝ) (w : C) :
        complexificationPart p ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : L), w⁆ =
          ⁅(t : L), complexificationPart p w⁆ := by
      rw [← lie_skew, map_neg, complexificationPart_lie_one_tmul, lie_skew]
    have htu : ⁅(t : L), u⁆ = q.re • u - q.im • v := by
      simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
        Complex.mul_re, sub_eq_add_neg, neg_smul] using
        congrArg (complexificationPart Complex.reLm) h
    have htv : ⁅(t : L), v⁆ = q.im • u + q.re • v := by
      simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
        Complex.mul_im] using congrArg (complexificationPart Complex.imLm) h
    have hskew (x : L) : B ⁅(t : L), x⁆ x = 0 := by
      have hh := LieModule.traceForm_apply_lie_apply ℝ L L (t : L) x x
      simpa [B] using hh
    have htu' := congrArg (fun x : L ↦ B x u) htu
    have htv' := congrArg (fun x : L ↦ B x v) htv
    simp only [hskew, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul] at htu' htv'
    have hsymm : B v u = B u v := LieModule.traceForm_comm ℝ L L v u
    rw [hsymm] at htu'
    change q.re = 0
    have hp : q.re * S = 0 := by
      have hq : q.re * (B u u + B v v) = 0 := by
        rw [mul_add]
        linarith only [htu', htv']
      dsimp only [S]
      rw [← mul_add, mul_left_comm, hq, mul_zero]
    exact (mul_eq_zero.mp hp).resolve_right hS.ne'
  have hf : f ∈ rootSpace a (-(β.1 : a → ℂ)) :=
    (rootSpace a _).smul_mem (s : ℂ)
      (conjugate_parts_mem_opposite_rootSpace b β hImag u v (heParts ▸ he))
  have hBc : Bc = B.baseChange ℂ := traceForm_baseChange ℝ L L ℂ
  have hefForm : Bc e f = (S : ℂ) := by
    rw [heParts, hBc]
    dsimp only [f, zbar, S]
    rw [map_smul, smul_eq_mul]
    have hform (x y : L) (c d : ℂ) : B.baseChange ℂ (c ⊗ₜ[ℝ] x) (d ⊗ₜ[ℝ] y) =
        B x y • (c * d) := LinearMap.BilinForm.baseChange_tmul B c x d y
    simp only [map_add, LinearMap.add_apply, map_sub]
    rw [hform u u 1 1, hform v u Complex.I 1, hform u v 1 Complex.I,
      hform v v Complex.I Complex.I, Complex.I_mul_I]
    rw [show B v u = B u v from LieModule.traceForm_comm ℝ L L v u]
    simp only [Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul, mul_one]
    ring
  let Z₀ := ⁅v, u⁆ - ⁅u, v⁆
  have heZ : ⁅e, zbar⁆ = Complex.I ⊗ₜ[ℝ] Z₀ := by
    rw [heParts]
    dsimp only [zbar, Z₀]
    simp only [lie_sub, add_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one, one_mul,
      lie_self, TensorProduct.tmul_sub]
    abel
  let Z := s • Z₀
  have hefZ : ⁅e, f⁆ = Complex.I ⊗ₜ[ℝ] Z := by
    dsimp only [f, Z]
    rw [lie_smul (s : ℂ) e zbar, heZ, TensorProduct.tmul_smul s Complex.I Z₀]
    rfl
  have hθZ : θ Z = Z := by
    dsimp only [Z, Z₀]
    rw [map_smul, map_sub, θ.map_lie, θ.map_lie, hu, hv]
    rcases hs with rfl | rfl <;> simp [neg_lie, lie_neg]
  have hBracket := IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  have hdMem : ⁅e, f⁆ ∈ a := by
    rw [hBracket]
    exact a.smul_mem _ (Subtype.property _)
  let d : a := ⟨⁅e, f⁆, hdMem⟩
  have hd0 : (d : C) ≠ 0 := by
    change ⁅e, f⁆ ≠ 0
    rw [hBracket]
    apply smul_ne_zero
    · rw [hefForm]
      exact_mod_cast hS.ne'
    · intro hz
      apply IsKilling.root_apply_cartanEquivDual_symm_ne_zero hβ
      have hz' : (IsKilling.cartanEquivDual a).symm β.1 = 0 := Subtype.ext hz
      rw [hz']
      change (β.1 : a →ₗ[ℂ] ℂ) 0 = 0
      exact map_zero _
  have hZ0 : Z ≠ 0 := by
    intro hz
    apply hd0
    change ⁅e, f⁆ = 0
    simp [hefZ, hz]
  have hD : 0 < -B Z Z := neg_pos.mpr
    (hθ.killingForm_neg (Module.End.mem_eigenspace_iff.mpr (by simpa using hθZ)) hZ0)
  have hdForm : Bc (d : C) (d : C) = ((-B Z Z : ℝ) : ℂ) := by
    change Bc ⁅e, f⁆ ⁅e, f⁆ = _
    rw [hefZ, hBc, LinearMap.BilinForm.baseChange_tmul, Complex.I_mul_I]
    simp [Algebra.smul_def]
  have hdInv : Bc (d : C) (d : C) = β.1 d * (S : ℂ) := by
    change LieModule.traceForm ℂ C C ⁅e, f⁆ (d : C) = _
    rw [LieModule.traceForm_apply_lie_apply]
    have hh : ⁅f, (d : C)⁆ = β.1 d • f := by
      have hdf : ⁅(d : C), f⁆ = (-β.1 d) • f :=
        IsKilling.lie_eq_smul_of_mem_rootSpace hf d
      rw [← lie_skew, hdf]
      change -((-β.1 d) • f) = _
      rw [neg_smul, neg_neg]
    rw [hh]
    change Bc e (β.1 d • f) = _
    rw [map_smul, hefForm, smul_eq_mul]
  let q := (-B Z Z) / S
  have hq : 0 < q := div_pos hD hS
  have hdq : β.1 d = (q : ℂ) := by
    have hn : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [hdForm] at hdInv
    push_cast [q]
    exact (eq_div_iff hn).mpr (by simpa using hdInv.symm)
  let r := Real.sqrt (2 / q)
  have hr : r * r * q = 2 := by
    rw [← pow_two, Real.sq_sqrt (by positivity : 0 ≤ 2 / q), div_mul_cancel₀ _ hq.ne']
  let e' := (r : ℂ) • e
  let f' := (r : ℂ) • f
  let Z' := (r * r) • Z
  have hE' : e' = (1 : ℂ) ⊗ₜ[ℝ] (r • u) + Complex.I ⊗ₜ[ℝ] (r • v) := by
    rw [show e' = (r : ℂ) • e from rfl, heParts, smul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  have hF' : f' = (s : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (r • u) - Complex.I ⊗ₜ[ℝ] (r • v)) := by
    dsimp only [f', f, zbar]
    rw [smul_comm (r : ℂ) (s : ℂ), smul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  let d' : a := ((r : ℂ) * (r : ℂ)) • d
  have hbr : ⁅e', f'⁆ = (d' : C) := by
    change ⁅(r : ℂ) • e, (r : ℂ) • f⁆ = ((r : ℂ) * (r : ℂ)) • ⁅e, f⁆
    rw [smul_lie (r : ℂ) e ((r : ℂ) • f), lie_smul (r : ℂ) e f, smul_smul]
  have hDZ : (d' : C) = Complex.I ⊗ₜ[ℝ] Z' := by
    change ((r : ℂ) * (r : ℂ)) • ⁅e, f⁆ = _
    rw [hefZ, TensorProduct.tmul_smul (r * r : ℝ) Complex.I Z, TensorProduct.smul_tmul']
    have hrI : (r * r : ℝ) • Complex.I = ((r : ℂ) * (r : ℂ)) • Complex.I := by
      change ((r * r : ℝ) : ℂ) * Complex.I = _
      rw [Complex.ofReal_mul]
      rfl
    rw [TensorProduct.smul_tmul' (r * r : ℝ) Complex.I Z, hrI]
  have hvalue : β.1 d' = 2 := by
    change (β.1 : a →ₗ[ℂ] ℂ) (((r : ℂ) * (r : ℂ)) • d) = 2
    rw [map_smul, Weight.toLinear_apply, hdq, smul_eq_mul]
    exact_mod_cast hr
  have he' : e' ∈ rootSpace a (β.1 : a → ℂ) := (rootSpace a _).smul_mem _ he
  have hf' : f' ∈ rootSpace a (-(β.1 : a → ℂ)) := (rootSpace a _).smul_mem _ hf
  have ht' : IsSl2Triple (d' : C) e' f' := by
    refine ⟨?_, hbr, ?_, ?_⟩
    · intro hz
      have hdz : d' = 0 := Subtype.ext hz
      rw [hdz] at hvalue
      simp at hvalue
    · have h := IsKilling.lie_eq_smul_of_mem_rootSpace he' d'
      rw [hvalue, two_smul] at h
      simpa [two_nsmul] using h
    · have h := IsKilling.lie_eq_smul_of_mem_rootSpace hf' d'
      change ⁅(d' : C), f'⁆ = (-β.1 d') • f' at h
      rw [hvalue, neg_smul, two_smul] at h
      simpa [two_nsmul] using h
  have hcoroot := ht'.h_eq_coroot hβ he' hf'
  refine ⟨r • u, r • v, Z', ?_, ?_, hcoroot.symm.trans hDZ, ?_, ?_, ?_⟩
  · rw [map_smul, hu, smul_comm r (-s)]
  · rw [map_smul, hv, smul_comm r (-s)]
  · rw [← hE', ← hF', ← hDZ]
    exact ht'
  · exact hE' ▸ he'
  · exact hF' ▸ hf'

set_option backward.isDefEq.respectTransparency false in
/-- A noncompact root space in the complexification of a real Cartan
admits conjugate root vectors whose bracket is the canonical coroot.
The real and imaginary parts are negated by the Cartan involution.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_normalized_conjugate_root_triple
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = -z) :
    ∃ u v Z : L, θ u = -u ∧ θ v = -v ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z ∧
      IsSl2Triple (Complex.I ⊗ₜ[ℝ] Z)
        ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
        ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra b) (-(β.1 : _ → ℂ)) := by
  simpa only [Complex.ofReal_one, neg_smul, one_smul] using
    exists_normalized_conjugate_root_triple_of_sign b β θ hθ 1 (Or.inl rfl)
      (by simpa only [neg_smul, one_smul] using hNC)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A maximal-length noncompact imaginary coroot is the imaginary
multiple of the compact direction of a real rank-one triple. The upper
adjoint eigenspace of the real diagonal member is one-dimensional.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_real_sl2Triple_of_maximal_noncompact_imaginaryCoroot
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    (B : (IsKilling.rootSystem (complexifiedLieSubalgebra b)).RootPositiveForm ℤ)
    (hmax : ∀ δ, B.rootLength δ ≤ B.rootLength β)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = -z) :
    ∃ H X Y : L, IsSl2Triple H X Y ∧ θ H = -H ∧ θ X = -Y ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) =
        Complex.I ⊗ₜ[ℝ] (X - Y) ∧
      ∀ W : L, ⁅H, W⁆ = (2 : ℝ) • W → ∃ r : ℝ, r • X = W := by
  let C := ℂ ⊗[ℝ] L
  let a := complexifiedLieSubalgebra b
  let : LieAlgebra ℚ C := LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ C
  let T : C := ((IsKilling.coroot β.1 : a) : C)
  obtain ⟨u, v, Z, hu, hv, hT, ht, he, hf⟩ :=
    exists_normalized_conjugate_root_triple b β θ hθ hNC
  let E := (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v
  let F := (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v
  let E' := (-Complex.I) • E
  let F' := Complex.I • F
  have hβ : (β.1 : a → ℂ) ≠ 0 := a.isNonZero_coe_root β
  have hE' : E' ∈ rootSpace a (β.1 : a → ℂ) := (rootSpace a _).smul_mem _ he
  have hF' : F' ∈ rootSpace a (-(β.1 : a → ℂ)) := (rootSpace a _).smul_mem _ hf
  have hTe : ⁅T, E'⁆ = (2 : ℂ) • E' := by
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hE' (IsKilling.coroot β.1)).trans
      (by rw [IsKilling.root_apply_coroot hβ])
  have hTf : ⁅T, F'⁆ = (-2 : ℂ) • F' := by
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hF' (IsKilling.coroot β.1)).trans
      (by change (-β.1 (IsKilling.coroot β.1)) • F' = _; rw [IsKilling.root_apply_coroot hβ])
  have hEF : ⁅E', F'⁆ = T := by
    calc
      ⁅E', F'⁆ = ⁅E, F⁆ := by
        dsimp only [E', F']
        rw [smul_lie (-Complex.I) E (Complex.I • F), lie_smul Complex.I E F,
          smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = T := ht.lie_e_f.trans hT.symm
  obtain ⟨c, hc, _, _⟩ := exists_lieEquiv_cayley_of_sl2Triple E' F' T
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a hβ hE')
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a (neg_ne_zero.mpr hβ) hF')
    hTe hTf hEF
  have hc' : c T = (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • u) := by
    rw [hc]
    dsimp only [E', F', E, F]
    simp only [smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul,
      sub_neg_eq_add, two_smul, TensorProduct.tmul_add]
    abel
  have hline : Module.finrank ℂ ((LieAlgebra.ad ℂ C T).eigenspace 2) = 1 := by
    rw [eigenspace_ad_coroot_two_eq_rootSpace_of_maximal_length a β B hmax]
    exact IsKilling.finrank_rootSpace_eq_one β.1 hβ
  obtain ⟨X, Y, ht', hXY, hZ⟩ :=
    exists_real_sl2Triple_of_conjugate_complex_sl2Triple θ u v Z hu hv ht
  refine ⟨(2 : ℝ) • u, X, Y, ht', ?_, hXY, hT.trans ?_, ?_⟩
  · rw [map_smul, hu, smul_neg]
  · rw [hZ]
  · intro W hW
    exact exists_real_smul_of_complex_ad_eigenspace _ X W ht'.e_ne_zero
      (ht'.lie_h_e_smul ℝ) hW T c hc' hline

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Complexification and transport of a split Cartan identify its roots
bijectively with the transported roots, preserving coroots, integral
Cartan pairings, and the canonical squared root lengths.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_cayleyCartan_rootEquiv_preserves_length
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let P := IsKilling.rootSystem a
    let Q := IsKilling.rootSystem bC
    ∃ f : a.root ≃ bC.root,
      (∀ i : a.root, ∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
        (f i).1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (i.1 v : ℂ)) ∧
      (∀ i : a.root, ((IsKilling.coroot (f i).1 : bC) : ℂ ⊗[ℝ] L) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
      (∀ i j : a.root, P.pairingIn ℤ i j = Q.pairingIn ℤ (f i) (f j)) ∧
      ∀ i : a.root, (P.posRootForm ℤ).rootLength i = (Q.posRootForm ℤ).rootLength (f i) := by
  classical
  intro aC bC P Q
  let hCartan : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbCartan : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
  have hmem (v : a) : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] v, rfl⟩
  have hforward (i : a.root) :
      ∃ β : bC.root,
        (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC, β.1 (e ⟨_, hv⟩) = (i.1 v : ℂ)) ∧
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) =
          c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L)) := by
    have hi := a.isNonZero_coe_root i
    obtain ⟨h, x, y, ht, hx, hy⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hi
    have hh := ht.h_eq_coroot hi hx hy
    obtain ⟨αC, hαC, hxC, hyC, hcor, htC⟩ :=
      exists_complexified_root_of_sl2Triple a i x y hx hy (hh ▸ ht)
    obtain ⟨β, hβ, hcor', _⟩ :=
      exists_transported_root_of_sl2Triple aC αC _ _ hxC hyC htC c
    exact ⟨β, fun v hv ↦ (hβ ⟨_, hv⟩).trans (hαC v hv),
      hcor'.trans (congrArg c hcor)⟩
  choose f hval hcor using hforward
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Weight.ext
    intro v
    apply Complex.ofReal_injective
    exact ((hval i v (hmem v)).symm.trans (congrArg
      (fun k : bC.root ↦ k.1 (e ⟨_, hmem v⟩)) hij)).trans (hval j v (hmem v))
  have hsurj : Function.Surjective f := by
    intro β
    obtain ⟨i, hi⟩ := exists_real_root_of_cayleyCartan_root a c β
    refine ⟨i, Subtype.ext (Weight.ext fun z ↦ ?_)⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    let d : aC →ₗ[ℂ] ℂ := ((f i).1 : bC →ₗ[ℂ] ℂ).comp e.toLinearMap -
      (β.1 : bC →ₗ[ℂ] ℂ).comp e.toLinearMap
    have hd : d = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
      intro v hv
      change (f i).1 (e ⟨_, hv⟩) - β.1 (e ⟨_, hv⟩) = 0
      rw [hval i v hv, hi v hv, sub_self]
    exact sub_eq_zero.mp (show d w = 0 by rw [hd, LinearMap.zero_apply])
  let F := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hpair (i j : a.root) : P.pairingIn ℤ i j = Q.pairingIn ℤ (F i) (F j) := by
    let v : a := IsKilling.coroot j.1
    have hv : e ⟨_, hmem v⟩ = IsKilling.coroot (f j).1 := Subtype.ext (hcor j).symm
    have heval : (f i).1 (IsKilling.coroot (f j).1) = (i.1 v : ℂ) := by
      rw [← hv]
      exact hval i v (hmem v)
    have hp : (P.pairingIn ℤ i j : ℝ) = i.1 v := P.algebraMap_pairingIn ℤ i j
    have hq : (Q.pairingIn ℤ (F i) (F j) : ℂ) = (f i).1 (IsKilling.coroot (f j).1) :=
      Q.algebraMap_pairingIn ℤ (F i) (F j)
    apply Int.cast_injective (α := ℂ)
    rw [hq, heval, ← hp, Complex.ofReal_intCast]
  refine ⟨F, hval, hcor, hpair, ?_⟩
  intro i
  change (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ i) (P.rootSpanMem ℤ i) =
    (Q.posRootForm ℤ).posForm (Q.rootSpanMem ℤ (F i)) (Q.rootSpanMem ℤ (F i))
  rw [P.posRootForm_posForm_apply_apply, Q.posRootForm_posForm_apply_apply]
  simp only [RootPairing.coroot'In_rootSpanMem_eq_pairingIn]
  exact Fintype.sum_equiv F _ _ (fun j ↦ by rw [hpair])

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension commutes with the image of a real Lie subalgebra
under a real Lie isomorphism.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem complexifiedLieSubalgebra_map_lieEquiv
    {U V : Type*} [LieRing U] [LieAlgebra ℝ U] [LieRing V] [LieAlgebra ℝ V]
    (a : LieSubalgebra ℝ U) (c : U ≃ₗ⁅ℝ⁆ V) :
    complexifiedLieSubalgebra (a.map c.toLieHom) =
      (complexifiedLieSubalgebra a).map (complexificationLieEquiv c).toLieHom := by
  let C := complexificationLieEquiv c
  have hpart (l : ℂ →ₗ[ℝ] ℝ) (z : ℂ ⊗[ℝ] U) :
      complexificationPart l (C z) = c (complexificationPart l z) :=
    complexificationPart_baseChange l c.toLinearEquiv.toLinearMap z
  apply le_antisymm
  · intro z hz
    let w := C.symm z
    have hCw : C w = z := C.apply_symm_apply z
    refine ⟨w, (mem_complexifiedLieSubalgebra_iff a w).mpr ?_, hCw⟩
    obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff (a.map c.toLieHom) z).mp hz
    have hpre (l : ℂ →ₗ[ℝ] ℝ) (h : complexificationPart l z ∈ a.map c.toLieHom) :
        complexificationPart l w ∈ a := by
      rw [← hCw, hpart] at h
      obtain ⟨v, hv, he⟩ := h
      exact (c.injective he) ▸ hv
    exact ⟨hpre Complex.reLm hr, hpre Complex.imLm hi⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp hz
    apply (mem_complexifiedLieSubalgebra_iff (a.map c.toLieHom) (C z)).mpr
    constructor
    · rw [hpart]
      exact ⟨_, hr, rfl⟩
    · rw [hpart]
      exact ⟨_, hi, rfl⟩

/-- Commuting real Lie automorphisms commute after scalar extension.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem complexificationLieEquiv_commutes
    (c d : L ≃ₗ⁅ℝ⁆ L) (h : ∀ x, c (d x) = d (c x)) (z : ℂ ⊗[ℝ] L) :
    complexificationLieEquiv c (complexificationLieEquiv d z) =
      complexificationLieEquiv d (complexificationLieEquiv c z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp only [complexificationLieEquiv_tmul, h]
  | add u v hu hv => simp only [map_add, hu, hv]

end Langlands.RealCoveringGroups
