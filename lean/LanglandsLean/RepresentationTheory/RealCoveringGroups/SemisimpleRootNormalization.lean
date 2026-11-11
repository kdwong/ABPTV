import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import Mathlib.Tactic.Module

/-!
# Semisimple root normalization

## Knowledge base

The home node is `unitary_shimura.semisimple_root_normalization`, in
`RepresentationTheory.RealCoveringGroups`. These are proper algebraic
constituents of ABPTV (4.3), not the full root-rotation structure theorem.

The root homomorphism is constructed from Mathlib's existing root triple,
Cartan positivity, and a positive square-root rescaling. It is not supplied
as a hypothesis in the existence theorems. The source is the existing
trace-zero matrix Lie algebra; the roots, root spaces, and canonical coroot
are the existing constructions for the specified splitting Cartan.

For an actual Lie group, every differential is the original `mfderiv` or
`mulAutDifferential`. Compact membership is proved from a global equality
between the actual compact differential range and the actual fixed Lie
subalgebra. That equality is an explicit structural hypothesis, not a
membership hypothesis for the desired root vector.

The entire ambient Lie algebra is assumed to have nondegenerate Killing
form. No general reductive comparison, compact fixed-space comparison,
integration theorem, exponential construction, or period assertion is proved.
Private matrix and root-space helpers are deliberately unmarked.

## Conversion glossary

The matrix entries in `sl2HomOfTriple` are coordinates of the original
trace-zero matrix, and its values lie in the original target Lie algebra.
The explicit target type in the compact fixed-space proof fixes the
existing tangent Lie bracket at the identity; `i 1 = 1` is the group
homomorphism identity. No new carrier, bracket, or differential is introduced.
-/

noncomputable section
open LieAlgebra LieModule
open scoped Matrix

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem diag (X : SpecialLinear.sl (Fin 2) ℝ) : X.val 1 1 = -X.val 0 0 := by
  have ht := X.property
  change Matrix.trace X.val = 0 at ht
  have ht' : X.val 0 0 + X.val 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  linarith

/-- The Lie homomorphism associated with an sl2 triple sends a trace-zero matrix X to X00 h + X01 e + X10 f, on the existing matrix Lie algebra.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
def sl2HomOfTriple {h e f : L} (ht : IsSl2Triple h e f) :
    SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L where
  toFun X := X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f
  map_add' X Y := by
    change (X.val 0 0 + Y.val 0 0) • h + (X.val 0 1 + Y.val 0 1) • e +
      (X.val 1 0 + Y.val 1 0) • f = _
    simp only [add_smul]
    module
  map_smul' c X := by
    change (c * X.val 0 0) • h + (c * X.val 0 1) • e + (c * X.val 1 0) • f = _
    simp only [smul_add, smul_smul, RingHom.id_apply]
  map_lie' {X Y} := by
    have hhe := ht.lie_h_e_smul ℝ
    have hhf := ht.lie_lie_smul_f ℝ
    have heh : ⁅e, h⁆ = -((2 : ℝ) • e) := by rw [← lie_skew, hhe]
    have hfh : ⁅f, h⁆ = (2 : ℝ) • f := by rw [← lie_skew, hhf, neg_neg]
    have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, ht.lie_e_f]
    change (X.val * Y.val - Y.val * X.val) 0 0 • h +
      (X.val * Y.val - Y.val * X.val) 0 1 • e +
      (X.val * Y.val - Y.val * X.val) 1 0 • f = _
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, diag,
      add_lie, lie_add, smul_lie, lie_smul, lie_self, hhe, hhf, heh, hfh, ht.lie_e_f, hfe,
      smul_zero]
    module

/-- The homomorphism associated with a triple sends the standard diagonal element to h.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomOfTriple_H {h e f : L} (ht : IsSl2Triple h e f) : sl2HomOfTriple ht sl2H = h := by
  change sl2H.val 0 0 • h + sl2H.val 0 1 • e + sl2H.val 1 0 • f = h
  norm_num [sl2H, SpecialLinear.val_singleSubSingle, Matrix.single]

/-- The homomorphism associated with a triple sends the standard upper root element to e.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomOfTriple_E {h e f : L} (ht : IsSl2Triple h e f) : sl2HomOfTriple ht sl2E = e := by
  change sl2E.val 0 0 • h + sl2E.val 0 1 • e + sl2E.val 1 0 • f = e
  norm_num [sl2E, SpecialLinear.val_single, Matrix.single]

/-- The homomorphism associated with a triple sends the standard lower root element to f.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2HomOfTriple_F {h e f : L} (ht : IsSl2Triple h e f) : sl2HomOfTriple ht sl2F = f := by
  change sl2F.val 0 0 • h + sl2F.val 0 1 • e + sl2F.val 1 0 • f = f
  norm_num [sl2F, SpecialLinear.val_single, Matrix.single]

/-- A nonzero homomorphism from the real trace-zero two-by-two matrices
takes the standard generators to an sl2 triple.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem sl2Hom_imageTriple (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0) :
    IsSl2Triple (φ sl2H) (φ sl2E) (φ sl2F) := by
  have hh : φ sl2H ≠ 0 := by
    intro hh
    have he : φ sl2E = 0 := by
      have ht := congrArg φ (sl2_isSl2Triple.lie_h_e_smul ℝ)
      simp only [φ.map_lie, hh, zero_lie, map_smul] at ht
      exact (smul_eq_zero.mp ht.symm).resolve_left (by norm_num)
    have hf : φ sl2F = 0 := by
      have ht := congrArg φ (sl2_isSl2Triple.lie_lie_smul_f ℝ)
      simp only [φ.map_lie, hh, zero_lie, map_smul, map_neg] at ht
      have ht' : (2 : ℝ) • φ sl2F = 0 := neg_eq_zero.mp ht.symm
      exact (smul_eq_zero.mp ht').resolve_left (by norm_num)
    exact normalizedRootGenerator_ne_zero φ hφ (by rw [normalizedRootGenerator_eq, he, hf, sub_self])
  refine ⟨hh, ?_, ?_, ?_⟩
  · rw [← φ.map_lie, sl2_isSl2Triple.lie_e_f]
  · rw [← φ.map_lie, sl2_isSl2Triple.lie_h_e_nsmul, map_nsmul]
  · rw [← φ.map_lie, sl2_isSl2Triple.lie_h_f_nsmul, map_neg, map_nsmul]

private theorem lower_image (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    φ sl2F = -ϑ (φ sl2E) := by
  have h := hτ sl2E
  rw [sl2NegativeTranspose_E, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

section Killing

variable [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

private theorem cartan_rootSpace_neg {ϑ : L ≃ₗ⁅ℝ⁆ L} (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (χ : a → ℝ) {x : L} (hx : x ∈ rootSpace a χ) :
    ϑ x ∈ rootSpace a (-χ) := by
  apply (Langlands.RootData.mem_lieRootSpace_iff a (-χ) (ϑ x)).mpr
  intro h
  have he := (Langlands.RootData.mem_lieRootSpace_iff a χ x).mp hx h
  calc
    ⁅(h : L), ϑ x⁆ = ϑ ⁅-(h : L), x⁆ := by
      rw [ϑ.map_lie, map_neg, ha, neg_neg]
    _ = ϑ ((-χ h) • x) := by rw [neg_lie, he, neg_smul]
    _ = (-χ) h • ϑ x := by rw [map_smul]; rfl

private theorem exists_cartan_root_triple (ϑ : L ≃ₗ⁅ℝ⁆ L) (hϑ : IsCartanInvolution ϑ)
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root) :
    ∃ e f : L, IsSl2Triple (IsKilling.coroot α.1 : L) e f ∧
      e ∈ rootSpace a α.1 ∧ f ∈ rootSpace a (-α.1) ∧
      ϑ e = -f ∧ ϑ f = -e := by
  have hα : α.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α
  obtain ⟨h, e, f, ht, he, hf⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hcor := ht.h_eq_coroot hα he hf
  have hθh : ϑ h = -h := by rw [hcor]; exact ha (IsKilling.coroot α.1)
  have hhh : 0 < killingForm ℝ L h h := by
    apply hϑ.killingForm_pos _ ht.h_ne_zero
    rw [Module.End.mem_eigenspace_iff]
    change ϑ h = (-1 : ℝ) • h
    simpa only [neg_one_smul] using hθh
  have hfh : ⁅f, h⁆ = (2 : ℝ) • f := by
    rw [← lie_skew, ht.lie_lie_smul_f ℝ, neg_neg]
  have hk : killingForm ℝ L h h = 2 * killingForm ℝ L e f := by
    calc
      killingForm ℝ L h h = killingForm ℝ L ⁅e, f⁆ h := by rw [ht.lie_e_f]
      _ = killingForm ℝ L e ⁅f, h⁆ := traceForm_apply_lie_apply ℝ L L e f h
      _ = 2 * killingForm ℝ L e f := by rw [hfh]; simp
  have hkef : 0 < killingForm ℝ L e f := by linarith
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (K := ℝ) (⟨f, hf⟩ : rootSpace a (-α.1)) (by simpa using ht.f_ne_zero)).mp
    (IsKilling.finrank_rootSpace_eq_one (-α.1) (by simpa using hα))
    ⟨ϑ e, cartan_rootSpace_neg a ha _ he⟩
  have hc' : c • f = ϑ e := congrArg Subtype.val hc
  have hp := hϑ.2 e ht.e_ne_zero
  change 0 < -killingForm ℝ L e (ϑ e) at hp
  rw [← hc', map_smul, smul_eq_mul] at hp
  have hcneg : c < 0 := by nlinarith
  let r := Real.sqrt (-c)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrsq : r * r = -c := Real.mul_self_sqrt (by linarith)
  have hrc : r⁻¹ * c = -r := by
    field_simp
    nlinarith
  let e' := r⁻¹ • e
  let f' := r • f
  have ht' : IsSl2Triple h e' f' := by
    constructor
    · exact ht.h_ne_zero
    · simp only [e', f', smul_lie, lie_smul, smul_smul, mul_inv_cancel₀ hr0, one_smul,
        ht.lie_e_f]
    · change ⁅h, r⁻¹ • e⁆ = _
      rw [lie_smul, ht.lie_h_e_nsmul]
      module
    · change ⁅h, r • f⁆ = _
      rw [lie_smul, ht.lie_h_f_nsmul, smul_neg]
      module
  have hθe : ϑ e' = -f' := by
    change ϑ (r⁻¹ • e) = -(r • f)
    rw [map_smul, ← hc', smul_smul, hrc, neg_smul]
  have hθf : ϑ f' = -e' := by
    have h := congrArg ϑ hθe
    rw [hϑ.1, map_neg] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  refine ⟨e', f', ?_, (rootSpace a α.1).smul_mem _ he,
    (rootSpace a (-α.1)).smul_mem _ hf, hθe, hθf⟩
  simpa only [hcor] using ht'

/-- For each root of a real splitting Cartan in a Lie algebra with nondegenerate Killing form, a Cartan involution negating the Cartan admits a nonzero compatible rank-one homomorphism. Its diagonal image is the existing canonical coroot and its upper image belongs to the actual root eigenspace.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem exists_cartan_root_sl2Hom (ϑ : L ≃ₗ⁅ℝ⁆ L) (hϑ : IsCartanInvolution ϑ)
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L,
      φ ≠ 0 ∧ φ sl2H = (IsKilling.coroot α.1 : L) ∧
      φ sl2E ∈ weightSpace L (α.1 : a → ℝ) ∧
      ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X) := by
  obtain ⟨e, f, ht, he, hf, hθe, hθf⟩ := exists_cartan_root_triple a ϑ hϑ ha α
  refine ⟨sl2HomOfTriple ht, ?_, sl2HomOfTriple_H ht, ?_, ?_⟩
  · intro hzero
    have hh := congrArg (fun ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L ↦ ψ sl2H) hzero
    rw [sl2HomOfTriple_H] at hh
    exact ht.h_ne_zero hh
  · rw [sl2HomOfTriple_E]
    exact (mem_weightSpace (M := L) _ _).mpr ((Langlands.RootData.mem_lieRootSpace_iff a _ e).mp he)
  · intro X
    change (-X.val 0 0) • (IsKilling.coroot α.1 : L) + (-X.val 1 0) • e + (-X.val 0 1) • f =
      ϑ (X.val 0 0 • (IsKilling.coroot α.1 : L) + X.val 0 1 • e + X.val 1 0 • f)
    rw [map_add, map_add, map_smul, map_smul, map_smul, ha, hθe, hθf]
    module

/-- A Cartan-compatible root homomorphism sends the lower generator into the opposite root space.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem cartan_root_hom_F_mem_rootSpace (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (he : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    φ sl2F ∈ rootSpace a (-α.1) := by
  rw [lower_image ϑ φ hτ]
  exact (rootSpace a (-α.1)).neg_mem
    (cartan_rootSpace_neg a ha _ (weightSpace_le_genWeightSpace L _ he))

/-- Every nonzero Cartan-compatible root homomorphism has the existing canonical coroot as its diagonal image.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem cartan_root_hom_H_eq_coroot (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (he : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    φ sl2H = (IsKilling.coroot α.1 : L) := by
  have he' : φ sl2E ∈ rootSpace a α.1 := (weightSpace_le_genWeightSpace L _) he
  have hf := cartan_root_hom_F_mem_rootSpace a ϑ ha α φ he hτ
  exact (sl2Hom_imageTriple φ hφ).h_eq_coroot (LieSubalgebra.isNonZero_coe_root α) he' hf

/-- The compact generators of two nonzero Cartan-compatible root homomorphisms differ by at most sign.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem cartan_root_generator_eq_or_eq_neg (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (ha : ∀ h : a, ϑ (h : L) = -(h : L)) (α : a.root)
    (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (heφ : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (heψ : ψ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτφ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (hτψ : ∀ X, ψ (sl2NegativeTranspose X) = ϑ (ψ X)) :
    normalizedRootGenerator ψ = normalizedRootGenerator φ ∨
      normalizedRootGenerator ψ = -normalizedRootGenerator φ := by
  have heφ' : φ sl2E ∈ rootSpace a α.1 := (weightSpace_le_genWeightSpace L _) heφ
  have heψ' : ψ sl2E ∈ rootSpace a α.1 := (weightSpace_le_genWeightSpace L _) heψ
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero'
    (K := ℝ) (⟨φ sl2E, heφ'⟩ : rootSpace a α.1)
    (by simpa using (sl2Hom_imageTriple φ hφ).e_ne_zero)).mp
    (IsKilling.finrank_rootSpace_eq_one α.1 (LieSubalgebra.isNonZero_coe_root α))
    ⟨ψ sl2E, heψ'⟩
  have hte : t • φ sl2E = ψ sl2E := congrArg Subtype.val ht
  have htf : ψ sl2F = t • φ sl2F := by
    calc
      ψ sl2F = -ϑ (ψ sl2E) := lower_image ϑ ψ hτψ
      _ = -ϑ (t • φ sl2E) := by rw [hte]
      _ = t • (-ϑ (φ sl2E)) := by rw [map_smul, smul_neg]
      _ = t • φ sl2F := by rw [← lower_image ϑ φ hτφ]
  have hH : ψ sl2H = φ sl2H :=
    (cartan_root_hom_H_eq_coroot a ϑ ha α ψ hψ heψ hτψ).trans (cartan_root_hom_H_eq_coroot a ϑ ha α φ hφ heφ hτφ).symm
  have htH : (t * t) • φ sl2H = φ sl2H := by
    calc
      (t * t) • φ sl2H = ⁅t • φ sl2E, t • φ sl2F⁆ := by
        rw [smul_lie, lie_smul, smul_smul, ← φ.map_lie, sl2_isSl2Triple.lie_e_f]
      _ = ⁅ψ sl2E, ψ sl2F⁆ := by rw [hte, ← htf]
      _ = ψ sl2H := by rw [← ψ.map_lie, sl2_isSl2Triple.lie_e_f]
      _ = φ sl2H := hH
  have hsq : t ^ 2 = (1 : ℝ) ^ 2 := by
    have hc := smul_left_injective ℝ (sl2Hom_imageTriple φ hφ).h_ne_zero
      (htH.trans (one_smul ℝ (φ sl2H)).symm)
    simpa only [pow_two, mul_one] using hc
  have hJ : normalizedRootGenerator ψ = t • normalizedRootGenerator φ := by
    rw [normalizedRootGenerator_eq, normalizedRootGenerator_eq, ← hte, htf, smul_sub]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ht | ht
  · left
    simpa only [ht, one_smul] using hJ
  · right
    simpa only [ht, neg_one_smul] using hJ

set_option backward.isDefEq.respectTransparency false in
/-- A real triple with diagonal member in the split Cartan and
one-dimensional upper adjoint eigenspace determines a split root.
Its compact direction is the prescribed normalized generator up to sign.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem exists_normalizedRootGenerator_eq_or_eq_neg_of_sl2Triple
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : Function.Involutive θ) (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j V, φ j (sl2NegativeTranspose V) = θ (φ j V))
    (H : a) (X Y : L) (ht : IsSl2Triple (H : L) X Y) (hXY : θ X = -Y)
    (hline : ∀ W : L, ⁅(H : L), W⁆ = (2 : ℝ) • W → ∃ r : ℝ, r • X = W) :
    ∃ j : a.root, X - Y = normalizedRootGenerator (φ j) ∨
      X - Y = -normalizedRootGenerator (φ j) := by
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one ℝ ht.e_ne_zero
  let χ : Module.Dual ℝ a := d.comp (-((LieAlgebra.ad ℝ L X).comp a.incl.toLinearMap))
  have hχ (h : a) : ⁅(h : L), X⁆ = χ h • X := by
    have hcomm : ⁅(H : L), (h : L)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero a a H h)
    obtain ⟨r, hr⟩ := hline ⁅(h : L), X⁆ (by
      rw [leibniz_lie, hcomm, zero_lie, zero_add, ht.lie_h_e_smul ℝ, lie_smul])
    have hχr : χ h = r := by
      change d (-⁅X, (h : L)⁆) = r
      rw [lie_skew, ← hr, map_smul, hd, smul_eq_mul, mul_one]
    exact hr.symm.trans (by rw [hχr])
  have hX : X ∈ weightSpace L (χ : a → ℝ) := (mem_weightSpace _ _).mpr hχ
  let w : Weight ℝ a L :=
    ⟨(χ : a → ℝ), fun h ↦ ht.e_ne_zero (by
      simpa only [h, LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace L _ hX)⟩
  have hnonzero : w.IsNonZero := by
    intro hz
    have hzH : χ H = 0 := congrFun hz H
    have hs := hχ H
    rw [hzH, zero_smul, ht.lie_h_e_smul ℝ] at hs
    exact (smul_ne_zero (by norm_num) ht.e_ne_zero) hs
  let j : a.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩⟩
  let ψ := sl2HomOfTriple ht
  have hψ : ψ ≠ 0 := by
    intro hz
    apply ht.e_ne_zero
    simpa only [ψ, sl2HomOfTriple_E, LieHom.zero_apply] using
      congrArg (fun f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L ↦ f sl2E) hz
  have hY : θ Y = -X := by
    have hz := congrArg θ hXY
    rw [hθ X, map_neg] at hz
    exact neg_eq_iff_eq_neg.mp hz.symm
  have hθψ (T : SpecialLinear.sl (Fin 2) ℝ) :
      ψ (sl2NegativeTranspose T) = θ (ψ T) := by
    change (-T.val 0 0) • (H : L) + (-T.val 1 0) • X + (-T.val 0 1) • Y =
      θ (T.val 0 0 • (H : L) + T.val 0 1 • X + T.val 1 0 • Y)
    rw [map_add, map_add, map_smul, map_smul, map_smul, ha, hXY, hY]
    module
  have heψ : ψ sl2E ∈ weightSpace L (j.1 : a → ℝ) := by
    change sl2HomOfTriple ht sl2E ∈ weightSpace L (χ : a → ℝ)
    rwa [sl2HomOfTriple_E]
  have hZ : normalizedRootGenerator ψ = X - Y := by
    rw [normalizedRootGenerator_eq, show ψ sl2E = X from sl2HomOfTriple_E ht,
      show ψ sl2F = Y from sl2HomOfTriple_F ht]
  refine ⟨j, ?_⟩
  simpa only [hZ] using cartan_root_generator_eq_or_eq_neg a θ ha j (φ j) ψ
    (hφ j) hψ (he j) heψ (hτ j) hθψ

end Killing

section Groups

open scoped Manifold ContDiff

variable {EG HG G EC HC C : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C]
  [LieGroup IC ∞ C] [CompactSpace C]

local instance semisimpleRootLieGroupSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance semisimpleRootTangentFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (i : C →* G) (θ : MulAut G)
  (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)

/-- In the stated semisimple splitting setting, an existing normalized rank-one homomorphism has the canonical coroot as its diagonal image when the actual Cartan differential negates the Cartan.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem normalizedRootHom_H_eq_coroot
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {α : a.root} {φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    (hφ : IsNormalizedRootHom (IC := IC) a i θ hθ hθi α φ) :
    φ sl2H = (IsKilling.coroot α.1 : GroupLieAlgebra IG G) :=
  cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hθ hθi) ha α φ hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2

/-- In the stated semisimple splitting setting, the compact generators of two existing normalized homomorphisms for the same actual root differ by at most sign.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem normalizedRootGenerator_eq_or_eq_neg
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {α : a.root} {φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
    (hφ : IsNormalizedRootHom (IC := IC) a i θ hθ hθi α φ)
    (hψ : IsNormalizedRootHom (IC := IC) a i θ hθ hθi α ψ) :
    normalizedRootGenerator ψ = normalizedRootGenerator φ ∨
      normalizedRootGenerator ψ = -normalizedRootGenerator φ :=
  cartan_root_generator_eq_or_eq_neg a (mulAutDifferential θ hθ hθi) ha α φ ψ hφ.2.1 hψ.2.1
    hφ.2.2.2.1 hψ.2.2.2.1 hφ.2.2.2.2.2 hψ.2.2.2.2.2

/-- An actual normalized rank-one homomorphism exists under the actual group Cartan condition, negation of the splitting Cartan, smoothness of the compact map, and equality of its actual differential range with the actual fixed Lie subalgebra.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem exists_normalizedRootHom
    (hCartan : IsGroupCartanInvolution (I := IG) θ)
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (hi : ContMDiff IC IG ∞ i)
    (hRange : LinearMap.range (mfderiv IC IG i (1 : C)).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule) (α : a.root) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G,
      IsNormalizedRootHom (IC := IC) a i θ hθ hθi α φ := by
  obtain ⟨φ, hφ, hh, he, hτ⟩ :=
    exists_cartan_root_sl2Hom a (mulAutDifferential θ hθ hθi)
      ((isGroupCartanInvolution_iff θ hθ hθi).mp hCartan).2 ha α
  refine ⟨φ, hi, hφ, ?_, he, ?_, hτ⟩
  · rw [hh]
    exact (IsKilling.coroot α.1).property
  · rw [hRange]
    apply (mem_fixedLieSubalgebra (L := GroupLieAlgebra IG G) _ _).mpr
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
      (hτ sl2CompactGenerator).symm

end Groups

end Langlands.RealCoveringGroups
