import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition

/-!
# Opposite roots for an invariant nondegenerate form

Home node: unitary_shimura.cartan_root_negation.
The generalized root decomposition and the ordinary root-space identities
show that the invariant form pairs every root space with its opposite.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- A nondegenerate invariant form makes ordinary adjoint root spaces
occur in opposite pairs, including when the full algebra has a center.

Blueprint: unitary_shimura.cartan_root_negation
-/
theorem rootSpace_neg_ne_bot_of_invariant_form
    {U : Type*} [LieRing U] [LieAlgebra ℂ U] [FiniteDimensional ℂ U]
    (h : LieSubalgebra ℂ U) [LieRing.IsNilpotent h]
    (hroot : ∀ a : h → ℂ, rootSpace h a = weightSpace U a)
    (B : LinearMap.BilinForm ℂ U) (hB : B.Nondegenerate) (hinv : B.lieInvariant U)
    {a : h → ℂ} (ha : rootSpace h a ≠ ⊥) : rootSpace h (-a) ≠ ⊥ := by
  intro hneg
  obtain ⟨x, hx, hx0⟩ := (⟨a, ha⟩ : Weight ℂ h U).exists_ne_zero
  have hxa := (mem_weightSpace a x).mp (hroot a ▸ hx)
  change ∀ H : h, ⁅(H : U), x⁆ = a H • x at hxa
  have hall (y : U) : B x y = 0 := by
    have hy : y ∈ ⨆ b : h → ℂ, rootSpace h b := by
      rw [iSup_genWeightSpace_eq_top ℂ h U]
      trivial
    induction hy using LieSubmodule.iSup_induction' with
    | mem b y hy =>
      by_cases hb : b = -a
      · have hy0 : y = 0 := by
          rw [hb, hneg, LieSubmodule.mem_bot] at hy
          exact hy
        rw [hy0, map_zero]
      · have hne : a + b ≠ 0 := by
          intro he
          exact hb (add_eq_zero_iff_neg_eq.mp he).symm
        obtain ⟨H, hH⟩ := Function.ne_iff.mp hne
        change a H + b H ≠ 0 at hH
        have hyb := (mem_weightSpace b y).mp (hroot b ▸ hy)
        change ∀ H : h, ⁅(H : U), y⁆ = b H • y at hyb
        have hi := hinv (H : U) x y
        simp only [hxa H, hyb H, map_smul, LinearMap.smul_apply, smul_eq_mul] at hi
        have hz : (a H + b H) * B x y = 0 := by
          rw [add_mul, hi, neg_add_cancel]
        exact (mul_eq_zero.mp hz).resolve_left hH
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  exact hx0 (hB.1 x hall)

/-- The ambient Killing form gives a nondegenerate invariant form on the
complexification of any injectively represented real compact subalgebra.

Blueprint: unitary_shimura.cartan_root_negation
-/
theorem exists_nondegenerate_invariantForm_of_fixed_image
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hfix : ∀ x, θ (d x) = d x) :
    ∃ B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] U),
      B.Nondegenerate ∧ B.lieInvariant (ℂ ⊗[ℝ] U) := by
  let B := (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
  have hself (x : U) (hx : B x x = 0) : x = 0 := by
    by_contra hne
    have hdx : d x ≠ 0 := fun he ↦ hne (hd (he.trans d.map_zero.symm))
    have hneg := hθ.killingForm_neg
      (Module.End.mem_eigenspace_iff.mpr (by simpa using hfix x)) hdx
    exact (ne_of_lt hneg) hx
  have hB : B.Nondegenerate := ⟨fun x hx ↦ hself x (hx x), fun x hx ↦ hself x (hx x)⟩
  let c := d.toLinearMap.baseChange ℂ
  let Bc := (killingForm ℂ (ℂ ⊗[ℝ] L)).compl₁₂ c c
  let e := Module.finBasis ℝ U
  have hM : LinearMap.BilinForm.toMatrix (e.baseChange ℂ) Bc =
      (LinearMap.BilinForm.toMatrix e B).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.baseChange_apply,
      Matrix.map_apply, Bc, LinearMap.compl₁₂_apply, c, LinearMap.baseChange_tmul]
    change traceForm ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L)
      (1 ⊗ₜ[ℝ] d (e i)) (1 ⊗ₜ[ℝ] d (e j)) = algebraMap ℝ ℂ (B (e i) (e j))
    rw [traceForm_baseChange, LinearMap.BilinForm.baseChange_tmul, one_mul,
      ← Algebra.algebraMap_eq_smul_one]
    rfl
  have hdet : (LinearMap.BilinForm.toMatrix e B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mp hB
  have hBc : Bc.Nondegenerate :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (e.baseChange ℂ)).mpr (by
      rw [hM]
      change ((algebraMap ℝ ℂ).mapMatrix (LinearMap.BilinForm.toMatrix e B)).det ≠ 0
      rw [← RingHom.map_det, ← map_zero (algebraMap ℝ ℂ)]
      exact (FaithfulSMul.algebraMap_injective ℝ ℂ).ne hdet)
  have hc (x y : ℂ ⊗[ℝ] U) : c ⁅x, y⁆ = ⁅c x, c y⁆ := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] x), map_zero, lie_zero]
      | tmul s y =>
        simp only [c, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
          LieHom.coe_toLinearMap]
        rw [d.map_lie]
      | add y z hy hz =>
        rw [lie_add (a ⊗ₜ[ℝ] x) y z, map_add, map_add, lie_add, hy, hz]
    | add x y hx hy => simp only [add_lie, map_add, hx, hy]
  refine ⟨Bc, hBc, ?_⟩
  intro x y z
  change killingForm ℂ (ℂ ⊗[ℝ] L) (c ⁅x, y⁆) (c z) =
    -killingForm ℂ (ℂ ⊗[ℝ] L) (c y) (c ⁅x, z⁆)
  rw [hc, hc]
  exact LieModule.traceForm_apply_lie_apply' ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) _ _ _

/-- Roots of the actual complexified inverse-image Cartan occur with
their opposites when the original injective differential has fixed image.

Blueprint: unitary_shimura.cartan_root_negation
-/
theorem rootSpace_neg_ne_bot_complexified_comap_of_fixed_image
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hfix : ∀ x, θ (d x) = d x)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra] :
    let A := complexifiedLieSubalgebra (b.comap d)
    letI : LieRing.IsNilpotent A := isNilpotent_complexified_comap_of_injective d hd b
    ∀ a : A → ℂ, rootSpace A a ≠ ⊥ → rootSpace A (-a) ≠ ⊥ := by
  let A := complexifiedLieSubalgebra (b.comap d)
  let : LieRing.IsNilpotent A := isNilpotent_complexified_comap_of_injective d hd b
  obtain ⟨B, hB, hinv⟩ := exists_nondegenerate_invariantForm_of_fixed_image θ hθ d hd hfix
  exact fun a ha ↦ rootSpace_neg_ne_bot_of_invariant_form A
    (rootSpace_complexified_comap_eq_weightSpace d hd b) B hB hinv ha

end Langlands.RealCoveringGroups
