import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import Mathlib.Tactic.Linarith

/-!
# Reality and conjugation of compact Cartan weights

Home node: unitary_shimura.compact_cartan_root_reality.
Negative definiteness of the actual invariant real form makes real adjoint
eigenvalues purely imaginary. Ordinary weight identities then give the
opposite ordinary weight under the original real conjugation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {U : Type*} [LieRing U] [LieAlgebra ℝ U]

/-- A nonzero complex eigenvector for a real adjoint operator has purely
imaginary eigenvalue when the invariant real form is negative definite.

Blueprint: unitary_shimura.compact_cartan_root_reality
-/
theorem re_eq_zero_of_negative_invariant_ad_eigenvector
    (B : LinearMap.BilinForm ℝ U) (hs : B.IsSymm)
    (hn : ∀ X ≠ 0, B X X < 0) (hinv : B.lieInvariant U)
    (X u v : U) (z : ℂ)
    (hne : (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v ≠ 0)
    (he : ⁅(1 : ℂ) ⊗ₜ[ℝ] X, (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v⁆ =
      z • ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)) : z.re = 0 := by
  have hnonneg (Y : U) : 0 ≤ -B Y Y := by
    by_cases hY : Y = 0
    · simp [hY]
    · exact (neg_pos.mpr (hn Y hY)).le
  let S := -B u u + -B v v
  have hS : 0 < S := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        exact hne (by simp [hu, hv])
      exact add_pos_of_nonneg_of_pos (hnonneg u) (neg_pos.mpr (hn v hv))
    · exact add_pos_of_pos_of_nonneg (neg_pos.mpr (hn u hu)) (hnonneg v)
  have hpart (p : ℂ →ₗ[ℝ] ℝ) (w : ℂ ⊗[ℝ] U) :
      complexificationPart p ⁅(1 : ℂ) ⊗ₜ[ℝ] X, w⁆ =
        ⁅X, complexificationPart p w⁆ := by
    rw [← lie_skew, map_neg, complexificationPart_lie_one_tmul, lie_skew]
  have hu : ⁅X, u⁆ = z.re • u - z.im • v := by
    simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
      Complex.mul_re, sub_eq_add_neg, neg_smul] using
      congrArg (complexificationPart Complex.reLm) he
  have hv : ⁅X, v⁆ = z.im • u + z.re • v := by
    simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
      Complex.mul_im] using congrArg (complexificationPart Complex.imLm) he
  have hskew (Y : U) : B ⁅X, Y⁆ Y = 0 := by
    have h := hinv X Y Y
    rw [hs.eq Y ⁅X, Y⁆] at h
    linarith
  have hu' := congrArg (fun Y : U ↦ B Y u) hu
  have hv' := congrArg (fun Y : U ↦ B Y v) hv
  simp only [hskew, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hu' hv'
  rw [hs.eq v u] at hu'
  have hp : z.re * S = 0 := by
    change z.re * (-B u u + -B v v) = 0
    rw [mul_add, mul_neg, mul_neg]
    linarith only [hu', hv']
  exact (mul_eq_zero.mp hp).resolve_right hS.ne'

/-- An ordinary weight of a complexified real Cartan is purely imaginary
on its original real vectors under a negative definite invariant form.

Blueprint: unitary_shimura.compact_cartan_root_reality
-/
theorem re_weight_on_real_cartan_eq_zero
    (B : LinearMap.BilinForm ℝ U) (hs : B.IsSymm)
    (hn : ∀ X ≠ 0, B X X < 0) (hinv : B.lieInvariant U)
    (a : LieSubalgebra ℝ U) (α : Module.Dual ℂ (complexifiedLieSubalgebra a))
    (E : ℂ ⊗[ℝ] U) (hE : E ≠ 0)
    (he : E ∈ weightSpace (ℂ ⊗[ℝ] U) (α : complexifiedLieSubalgebra a → ℂ))
    (t : a) (ht : (1 : ℂ) ⊗ₜ[ℝ] (t : U) ∈ complexifiedLieSubalgebra a) :
    (α ⟨_, ht⟩).re = 0 := by
  let u := complexificationPart Complex.reLm E
  let v := complexificationPart Complex.imLm E
  have hparts : E = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v :=
    complexification_eq_parts E
  have heigen := (mem_weightSpace _ _).mp he (⟨_, ht⟩ : complexifiedLieSubalgebra a)
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : U), E⁆ = α ⟨_, ht⟩ • E at heigen
  rw [hparts] at heigen hE
  exact re_eq_zero_of_negative_invariant_ad_eigenvector B hs hn hinv t u v _ hE heigen

/-- Real conjugation carries an ordinary Cartan weight vector to the
opposite ordinary weight when the weight is imaginary on the real Cartan.

Blueprint: unitary_shimura.compact_cartan_root_reality
-/
theorem conjugate_parts_mem_opposite_weightSpace
    (a : LieSubalgebra ℝ U) (α : Module.Dual ℂ (complexifiedLieSubalgebra a))
    (himag : ∀ (t : a) (ht : (1 : ℂ) ⊗ₜ[ℝ] (t : U) ∈ complexifiedLieSubalgebra a),
      (α ⟨_, ht⟩).re = 0)
    (u v : U)
    (he : (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v ∈
      weightSpace (ℂ ⊗[ℝ] U) (α : complexifiedLieSubalgebra a → ℂ)) :
    (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v ∈
      weightSpace (ℂ ⊗[ℝ] U) ((-α : Module.Dual ℂ _) : _ → ℂ) := by
  let A := complexifiedLieSubalgebra a
  let F := (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v
  let f : A →ₗ[ℂ] (ℂ ⊗[ℝ] U) :=
    -((ad ℂ (ℂ ⊗[ℝ] U) F).comp A.incl.toLinearMap) + α.smulRight F
  have hf (H : A) : f H = ⁅(H : ℂ ⊗[ℝ] U), F⁆ + α H • F := by
    change -⁅F, (H : ℂ ⊗[ℝ] U)⁆ + α H • F = _
    rw [lie_skew]
  have hf0 : f = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro t ht
    let H : A := ⟨_, ht⟩
    let z := α H
    have hre : z.re = 0 := himag t ht
    have h := (mem_weightSpace _ _).mp he H
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : U), (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v⁆ =
      z • ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) at h
    have hpart (p : ℂ →ₗ[ℝ] ℝ) (w : ℂ ⊗[ℝ] U) :
        complexificationPart p ⁅(1 : ℂ) ⊗ₜ[ℝ] (t : U), w⁆ =
          ⁅(t : U), complexificationPart p w⁆ := by
      rw [← lie_skew, map_neg, complexificationPart_lie_one_tmul, lie_skew]
    have hu : ⁅(t : U), u⁆ = -z.im • v := by
      simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
        Complex.mul_re, hre] using congrArg (complexificationPart Complex.reLm) h
    have hv : ⁅(t : U), v⁆ = z.im • u := by
      simpa [hpart, complexificationPart_tmul, smul_add, TensorProduct.smul_tmul',
        Complex.mul_im, hre] using congrArg (complexificationPart Complex.imLm) h
    change f H = 0
    rw [hf]
    let w := ⁅(H : ℂ ⊗[ℝ] U), F⁆ + α H • F
    change w = 0
    have hwre : complexificationPart Complex.reLm w = 0 := by
      change complexificationPart Complex.reLm
        (⁅(1 : ℂ) ⊗ₜ[ℝ] (t : U), F⁆ + z • F) = 0
      rw [map_add, hpart]
      simp [F, smul_sub, TensorProduct.smul_tmul', complexificationPart_tmul,
        Complex.mul_re, hre, hu]
    have hwim : complexificationPart Complex.imLm w = 0 := by
      change complexificationPart Complex.imLm
        (⁅(1 : ℂ) ⊗ₜ[ℝ] (t : U), F⁆ + z • F) = 0
      rw [map_add, hpart]
      simp [F, smul_sub, TensorProduct.smul_tmul', complexificationPart_tmul,
        Complex.mul_im, hre, hv]
    rw [complexification_eq_parts w, hwre, hwim]
    simp
  apply (mem_weightSpace _ _).mpr
  intro H
  have hH : f H = 0 := by rw [hf0, LinearMap.zero_apply]
  rw [hf] at hH
  change ⁅(H : ℂ ⊗[ℝ] U), F⁆ = -(α H) • F
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hH

/-- The actual ambient Killing pullback supplies the negative form for
every real adjoint eigenvector in the original fixed algebra.

Blueprint: unitary_shimura.compact_cartan_root_reality
-/
theorem re_eq_zero_of_fixed_image_ad_eigenvector
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d) (hfix : ∀ x, θ (d x) = d x)
    (X : U) (E : ℂ ⊗[ℝ] U) (z : ℂ) (hE : E ≠ 0)
    (he : ⁅(1 : ℂ) ⊗ₜ[ℝ] X, E⁆ = z • E) : z.re = 0 := by
  let B : LinearMap.BilinForm ℝ U :=
    (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
  have hs : B.IsSymm := ⟨fun x y ↦ LieModule.traceForm_comm ℝ L L (d x) (d y)⟩
  have hn (x : U) (hx : x ≠ 0) : B x x < 0 := by
    exact hθ.killingForm_neg ((mem_fixedLieSubalgebra θ (d x)).mpr (hfix x))
      (fun he ↦ hx (hd (he.trans d.map_zero.symm)))
  have hi : B.lieInvariant U := by
    intro x y z
    change killingForm ℝ L (d ⁅x, y⁆) (d z) = -killingForm ℝ L (d y) (d ⁅x, z⁆)
    rw [d.map_lie, d.map_lie]
    exact LieModule.traceForm_apply_lie_apply' ℝ L L _ _ _
  rw [complexification_eq_parts E] at he hE
  exact re_eq_zero_of_negative_invariant_ad_eigenvector B hs hn hi X _ _ z hE he

end Langlands.RealCoveringGroups
