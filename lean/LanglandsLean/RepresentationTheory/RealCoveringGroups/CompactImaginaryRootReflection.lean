import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-!
# Reflections in compact imaginary roots

Home node: `unitary_shimura.compact_imaginary_root_reflections`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section Normalization
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A compact imaginary root admits a normalized complex root triple whose opposite
root vectors are negative conjugates; its compact generator is a real fixed vector.

Blueprint: unitary_shimura.compact_imaginary_root_reflections
-/
theorem exists_normalized_compact_conjugate_root_triple
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hComp : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = z) :
    ∃ u v Z : L, θ u = u ∧ θ v = v ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z ∧
      IsSl2Triple (Complex.I ⊗ₜ[ℝ] Z)
        ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
        (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ) ∧
      (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∈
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
  let f := -((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v
  have hθe := hComp e he
  rw [heParts] at hθe
  simp only [map_add, complexificationLieEquiv_tmul] at hθe
  have hu : θ u = u := by
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.reLm) hθe
  have hv : θ v = v := by
    simpa [complexificationPart_tmul] using congrArg (complexificationPart Complex.imLm) hθe
  have hpos (x : L) (hx : θ x = x) (hx0 : x ≠ 0) : 0 < -B x x :=
    neg_pos.mpr (hθ.killingForm_neg ((mem_fixedLieSubalgebra θ x).mpr hx) hx0)
  have hnonneg (x : L) (hx : θ x = x) : 0 ≤ -B x x := by
    by_cases h0 : x = 0
    · simp [h0]
    · exact (hpos x hx h0).le
  let S := -B u u + -B v v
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
      change q.re * (-B u u + -B v v) = 0
      rw [mul_add, mul_neg, mul_neg]
      linarith only [htu', htv']
    exact (mul_eq_zero.mp hp).resolve_right hS.ne'
  have hf : f ∈ rootSpace a (-(β.1 : a → ℂ)) := by
    have hbar := conjugate_parts_mem_opposite_rootSpace b β hImag u v (heParts ▸ he)
    have hfEq : f = -((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) := by
      dsimp only [f]
      abel
    rw [hfEq]
    exact (rootSpace a _).neg_mem hbar
  have hBc : Bc = B.baseChange ℂ := traceForm_baseChange ℝ L L ℂ
  have hefForm : Bc e f = (S : ℂ) := by
    have hfEq : f = -((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) := by
      dsimp only [f]
      abel
    have hbarForm : Bc e ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
        ((B u u + B v v : ℝ) : ℂ) := by
      rw [heParts, hBc]
      have hform (x y : L) (c d : ℂ) : B.baseChange ℂ (c ⊗ₜ[ℝ] x) (d ⊗ₜ[ℝ] y) =
          B x y • (c * d) := LinearMap.BilinForm.baseChange_tmul B c x d y
      simp only [map_add, LinearMap.add_apply, map_sub]
      rw [hform u u 1 1, hform v u Complex.I 1, hform u v 1 Complex.I,
        hform v v Complex.I Complex.I, Complex.I_mul_I]
      rw [show B v u = B u v from LieModule.traceForm_comm ℝ L L v u]
      simp only [Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_add, mul_one]
      ring
    rw [hfEq, map_neg, hbarForm]
    simp only [S, Complex.ofReal_add, Complex.ofReal_neg, neg_add_rev]
    abel
  let Z := ⁅u, v⁆ - ⁅v, u⁆
  have hefZ : ⁅e, f⁆ = Complex.I ⊗ₜ[ℝ] Z := by
    rw [heParts]
    dsimp only [f, Z]
    simp only [lie_add, add_lie, lie_neg, LieAlgebra.ExtendScalars.bracket_tmul,
      mul_one, one_mul, lie_self, TensorProduct.tmul_sub, TensorProduct.tmul_neg]
    abel
  have hθZ : θ Z = Z := by
    dsimp only [Z]
    simp only [map_sub, θ.map_lie, hu, hv, neg_lie, lie_neg, neg_neg]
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
  have hF' : f' = -((1 : ℂ) ⊗ₜ[ℝ] (r • u)) + Complex.I ⊗ₜ[ℝ] (r • v) := by
    dsimp only [f', f]
    rw [smul_add, smul_neg, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  let d' : a := ((r : ℂ) * (r : ℂ)) • d
  have hbr : ⁅e', f'⁆ = (d' : C) := by
    change ⁅(r : ℂ) • e, (r : ℂ) • f⁆ = ((r : ℂ) * (r : ℂ)) • ⁅e, f⁆
    rw [smul_lie (r : ℂ) e ((r : ℂ) • f), lie_smul (r : ℂ) e f, smul_smul]
  have hDZ : (d' : C) = Complex.I ⊗ₜ[ℝ] Z' := by
    change ((r : ℂ) * (r : ℂ)) • ⁅e, f⁆ = _
    rw [hefZ, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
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
  · rw [map_smul, hu]
  · rw [map_smul, hv]
  · rw [← hE', ← hF', ← hDZ]
    exact ht'
  · exact hE' ▸ he'
  · exact hF' ▸ hf'

end Normalization

section ComplexReflection
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem compact_root_adjoint_on_cartan
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    (E F : L) (ht : IsSl2Triple ((IsKilling.coroot β.1 : b) : L) E F)
    (he : E ∈ rootSpace b (β.1 : b → ℂ))
    (hf : F ∈ rootSpace b (-(β.1 : b → ℂ))) :
    let U := (2⁻¹ : ℂ) • (E - F)
    ∀ h : b,
      ⁅U, ⁅U, (h : L)⁆⁆ = (-(2⁻¹ : ℂ) * β.1 h) •
        ((IsKilling.coroot β.1 : b) : L) ∧
      ⁅U, ⁅U, ⁅U, (h : L)⁆⁆⁆ = -⁅U, (h : L)⁆ := by
  intro U h
  let H : L := ((IsKilling.coroot β.1 : b) : L)
  let Y := E - F
  have hHE : ⁅H, E⁆ = (2 : ℂ) • E := ht.lie_h_e_smul ℂ
  have hHF : ⁅H, F⁆ = -((2 : ℂ) • F) := ht.lie_lie_smul_f ℂ
  have hhE : ⁅(h : L), E⁆ = β.1 h • E :=
    IsKilling.lie_eq_smul_of_mem_rootSpace he h
  have hhF : ⁅(h : L), F⁆ = -(β.1 h) • F := by
    simpa only [Pi.neg_apply, LieSubalgebra.coe_bracket_of_module] using
      IsKilling.lie_eq_smul_of_mem_rootSpace hf h
  have hYH : ⁅Y, H⁆ = (-2 : ℂ) • (E + F) := by
    dsimp only [Y]
    rw [sub_lie, ← lie_skew E H, ← lie_skew F H, hHE, hHF]
    module
  have hYsum : ⁅Y, E + F⁆ = (2 : ℂ) • H := by
    dsimp only [Y]
    rw [lie_add, sub_lie, sub_lie, lie_self, lie_self, ht.lie_e_f,
      ← lie_skew F E, ht.lie_e_f]
    module
  have hYh : ⁅Y, (h : L)⁆ = -(β.1 h) • (E + F) := by
    dsimp only [Y]
    rw [sub_lie, ← lie_skew E (h : L), ← lie_skew F (h : L), hhE, hhF]
    module
  have hYYh : ⁅Y, ⁅Y, (h : L)⁆⁆ = (-(2 : ℂ) * β.1 h) • H := by
    rw [hYh, lie_smul, hYsum, smul_smul]
    module
  have hYYYh : ⁅Y, ⁅Y, ⁅Y, (h : L)⁆⁆⁆ = (-4 : ℂ) • ⁅Y, (h : L)⁆ := by
    rw [hYYh, lie_smul, hYH, hYh, smul_smul, smul_smul]
    module
  constructor
  · change ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, (h : L)⁆⁆ = _
    rw [smul_lie, smul_lie, lie_smul, hYYh]
    module
  · change ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, ⁅(2⁻¹ : ℂ) • Y, (h : L)⁆⁆⁆ = _
    rw [smul_lie, smul_lie, lie_smul, smul_lie, lie_smul, lie_smul, hYYYh]
    module

end ComplexReflection

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
private theorem cartanInvolution_of_intertwining_lieEquiv
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [LieAlgebra.IsSemisimple ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    [LieAlgebra.IsSemisimple ℝ L₂]
    (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (ϑ : L₁ ≃ₗ⁅ℝ⁆ L₁) (θ : L₂ ≃ₗ⁅ℝ⁆ L₂)
    (hθ : IsCartanInvolution θ) (he : ∀ x, e (ϑ x) = θ (e x)) :
    IsCartanInvolution ϑ := by
  constructor
  · intro x
    exact e.injective ((he (ϑ x)).trans ((congrArg θ (he x)).trans (hθ.1 (e x))))
  · intro x hx
    have hxe : e x ≠ 0 := fun hz ↦ hx (e.injective (hz.trans e.map_zero.symm))
    have h := hθ.2 (e x) hxe
    change 0 < -killingForm ℝ L₂ (e x) (θ (e x)) at h
    change 0 < -killingForm ℝ L₁ x (ϑ x)
    rw [← LieAlgebra.killingForm_of_equiv_apply e x (ϑ x), he]
    exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The reflection in a compact imaginary root is induced on the full complexified
Cartan by an element of the original covering compact identity component.

Blueprint: unitary_shimura.compact_imaginary_root_reflections
-/
theorem exists_preimageIdentity_adjoint_eq_compact_root_reflection
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
    (β : (complexifiedLieSubalgebra b).root)
    (hComp : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = z) :
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∀ h : complexifiedLieSubalgebra b,
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (h : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
          (h : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) - β.1 h •
            ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) :
              ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let : Finite C.proj.ker := proj_ker_finite C
  let r := ρ.comp C.proj
  have hr : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ r := hρ.comp hC.2
  let : Finite r.ker := by
    change Finite (ρ.comp C.proj).ker
    rw [MonoidHom.ker_comp_of_injective C.proj ρ hρi]
    infer_instance
  let bC := complexifiedLieSubalgebra b
  let LC := ℂ ⊗[ℝ] L
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  obtain ⟨U, V, Z, hu, hv, hcor, ht, he, hf⟩ :=
    exists_normalized_compact_conjugate_root_triple b β ϑ hCartan hComp
  let Ec : LC := (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V
  let Fc : LC := -((1 : ℂ) ⊗ₜ[ℝ] U) + Complex.I ⊗ₜ[ℝ] V
  let H : LC := ((IsKilling.coroot β.1 : bC) : LC)
  have htH : IsSl2Triple H Ec Fc := by
    dsimp only [H]
    rw [hcor]
    exact ht
  have hU : (2⁻¹ : ℂ) • (Ec - Fc) = (1 : ℂ) ⊗ₜ[ℝ] U := by
    dsimp only [Ec, Fc]
    module
  have hY : θd (e U) = e U := (hϑ U).symm.trans (congrArg e hu)
  let K := C.preimage (cartanFixedSubgroup θ)
  let p (t : ℝ) := lieGroupExp (I := I) (t • U)
  have hproj (t : ℝ) : C.proj (p t) = lieGroupExp (I := J) (t • e U) := by
    rw [show p t = lieGroupExp (I := I) (t • U) from rfl,
      lieGroupExp_naturality C.proj hC.2]
    change lieGroupExp (I := J) (e (t • U)) = _
    rw [map_smul]
  have hp (t : ℝ) : p t ∈ K := by
    change C.proj (p t) ∈ cartanFixedSubgroup θ
    apply (mem_cartanFixedSubgroup θ (C.proj (p t))).mpr
    rw [hproj]
    have h := lieGroupExp_naturality θ.toMonoidHom hs (t • e U)
    change θ (lieGroupExp (I := J) (t • e U)) =
      lieGroupExp (I := J) (θd (t • e U)) at h
    have hscale : θd (t • e U) = t • e U :=
      (θd.map_smul t (e U)).trans (congrArg (fun z : GroupLieAlgebra J D ↦ t • z) hY)
    exact h.trans (congrArg (fun z : GroupLieAlgebra J D ↦ lieGroupExp (I := J) z) hscale)
  let q (t : ℝ) : K := ⟨p t, hp t⟩
  have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) U).continuous.subtype_mk _
  have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
  have hpi : Real.pi ∈ connectedComponent (0 : ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  refine ⟨q Real.pi, ?_, ?_⟩
  · simpa only [hq₀] using hq.mapsTo_connectedComponent 0 hpi
  · let A := complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (p Real.pi))
    let D : bC →ₗ[ℂ] LC :=
      (A.toLinearEquiv.toLinearMap.comp bC.incl.toLinearMap) - bC.incl.toLinearMap +
        (β.1 : bC →ₗ[ℂ] ℂ).smulRight H
    have hD : D = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul b D
      intro x hx
      let xC : bC := ⟨(1 : ℂ) ⊗ₜ[ℝ] (x : L), hx⟩
      obtain ⟨h2, h3⟩ := compact_root_adjoint_on_cartan bC β Ec Fc htH he hf xC
      rw [hU] at h2 h3
      have hCube : ⁅U, ⁅U, ⁅U, (x : L)⁆⁆⁆ = -⁅U, (x : L)⁆ := by
        simpa [xC, LieAlgebra.ExtendScalars.bracket_tmul, complexificationPart_tmul] using
          congrArg (complexificationPart Complex.reLm) h3
      have hExp : A (xC : LC) = (xC : LC) +
          (2 : ℂ) • ⁅(1 : ℂ) ⊗ₜ[ℝ] U, ⁅(1 : ℂ) ⊗ₜ[ℝ] U, (xC : LC)⁆⁆ := by
        change (1 : ℂ) ⊗ₜ[ℝ]
          LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Real.pi • U)) (x : L) = _
        rw [lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker r hr U (x : L) hCube]
        norm_num [xC, LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      change A (xC : LC) - (xC : LC) + β.1 xC • H = 0
      rw [hExp, h2]
      module
    intro h
    have hz : D h = 0 := by rw [hD]; rfl
    change A (h : LC) - (h : LC) + β.1 h • H = 0 at hz
    change A (h : LC) = (h : LC) - β.1 h • H
    apply sub_eq_zero.mp
    calc
      A (h : LC) - ((h : LC) - β.1 h • H) =
          A (h : LC) - (h : LC) + β.1 h • H := by module
      _ = 0 := hz

set_option backward.isDefEq.respectTransparency false in
/-- A compact imaginary root reflection is realized simultaneously on every ambient
coroot by one element of the original covering compact identity component.

Blueprint: unitary_shimura.compact_imaginary_root_reflections
-/
theorem exists_preimageIdentity_conjugates_coroots_of_compact_root_reflection
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
    (β : (complexifiedLieSubalgebra b).root)
    (hComp : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = z) :
    let bC := complexifiedLieSubalgebra b
    let P := IsKilling.rootSystem bC
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∀ γ : bC.root,
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            ((P.coroot γ : bC) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
          ((P.coroot (P.reflectionPerm β γ) : bC) :
            ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := by
  intro bC P
  obtain ⟨k, hk, hAd⟩ := exists_preimageIdentity_adjoint_eq_compact_root_reflection
    C hC θ hs hi ρ hρ hρi hθ ϑ hϑ b β hComp
  refine ⟨k, hk, fun γ ↦ ?_⟩
  rw [hAd (P.coroot γ)]
  have h : P.coroot (P.reflectionPerm β γ) = P.coroot γ - P.pairing β γ • P.coroot β := by
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot]
  exact (congrArg (Subtype.val : complexifiedLieSubalgebra b →
    ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) h).symm

end Langlands.RealCoveringGroups
