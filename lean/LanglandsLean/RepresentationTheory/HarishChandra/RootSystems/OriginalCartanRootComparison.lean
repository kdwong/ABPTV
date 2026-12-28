import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexifiedRootEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanPullback

/-!
# Root and half-sum comparison in the original inducing coordinates

The covering differential preserves the canonical coroot. The positive
root sum in the complexified covering Cartan evaluates on real tensors
as the original normalized inducing half-sum.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct Classical

namespace Langlands.RealCoveringGroups

variable {Lhat L A : Type*} [LieRing Lhat] [LieAlgebra ℝ Lhat] [FiniteDimensional ℝ Lhat]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  [AddCommGroup A] [Module ℝ A]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The intrinsic positive-root half-sum agrees on the real covering
Cartan with the half-sum used in the original normalized induction.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem intrinsic_halfSum_eq_normalized_halfSum_on_real_cartan
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (H : a) (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : Lhat) = (H : L))
    (eA : a.comap r.toLieHom ≃ₗ[ℝ] A) (c : A ≃ₗ[ℝ] a)
    (hcoords : ∀ X : a.comap r.toLieHom, (c (eA X) : L) = r (X : Lhat))
    (HC : complexifiedLieSubalgebra (a.comap r.toLieHom))
    (hHC : (HC : ℂ ⊗[ℝ] Lhat) = 1 ⊗ₜ[ℝ] (Hhat : Lhat)) :
    let ahat := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra ahat
    let : ahat.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra ahat
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.toLinearMap)
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let ρC := (1 / 2 : ℂ) • ∑ β ∈ Finset.univ.filter (fun β : h.root ↦ 0 < (β.1 HC).re),
      (β.1 : Module.Dual ℂ h)
    ∀ (X : ahat) (Z : h), (Z : ℂ ⊗[ℝ] Lhat) = 1 ⊗ₜ[ℝ] (X : Lhat) → ρC Z = ρ (eA X) := by
  dsimp only
  let ahat := a.comap r.toLieHom
  let h := complexifiedLieSubalgebra ahat
  let : ahat.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
  let : IsTriangularizable ℝ ahat Lhat := isTriangularizable_comap_lieEquiv r a
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra ahat
  let : IsKilling ℝ Lhat := r.symm.isKilling
  obtain ⟨e₁, hv₁, _⟩ := exists_rootEquiv_comap_lieEquiv r a
  obtain ⟨e₂, hv₂, _⟩ := exists_rootEquiv_complexifiedSplitCartan ahat
  let e : a.root ≃ h.root := e₁.trans e₂
  have hval (α : a.root) (X : ahat) (Z : h) (hZ : (Z : ℂ ⊗[ℝ] Lhat) = 1 ⊗ₜ[ℝ] (X : Lhat)) :
      (e α).1 Z = (α.1 (c (eA X)) : ℂ) := by
    change (e₂ (e₁ α)).1 Z = _
    rw [hv₂ (e₁ α) X Z hZ, hv₁]
    exact congrArg (fun x : a ↦ (α.1 x : ℂ)) (Subtype.ext (hcoords X).symm)
  have hpos (α : a.root) : 0 < α.1 H ↔ 0 < ((e α).1 HC).re := by
    rw [hval α Hhat HC hHC, Complex.ofReal_re]
    have he : c (eA Hhat) = H := Subtype.ext ((hcoords Hhat).trans hH)
    rw [he]
  let rootAt (α : a.root) : A →ₗ[ℝ] ℝ := (α.1 : a →ₗ[ℝ] ℝ).comp c.toLinearMap
  have hinj : Function.Injective rootAt := by
    intro α β he
    apply Subtype.ext
    apply Weight.ext
    intro X
    obtain ⟨Y, rfl⟩ := c.surjective X
    exact DFunLike.congr_fun he Y
  intro X Z hZ
  let S := Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)
  let T := Finset.univ.filter (fun β : h.root ↦ 0 < (β.1 HC).re)
  have heval :
      (∑ α ∈ S, (rootAt α (eA X) : ℂ)) = ∑ β ∈ T, β.1 Z := by
    apply Finset.sum_equiv e
    · intro α
      simpa only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] using hpos α
    · intro α _
      exact (hval α X Z hZ).symm
  have hsum (Y : A) : (∑ α ∈ S.image rootAt, α) Y = ∑ α ∈ S, rootAt α Y := by
    rw [Finset.sum_image hinj.injOn, LinearMap.sum_apply]
  change (1 / 2 : ℂ) * (∑ β ∈ T, (β.1 : Module.Dual ℂ h)) Z =
    (1 / 2 : ℝ) • ((∑ α ∈ S.image rootAt, α) (eA X) : ℂ)
  rw [LinearMap.sum_apply]
  change (1 / 2 : ℂ) * (∑ β ∈ T, β.1 Z) =
    (1 / 2 : ℝ) • ((∑ α ∈ S.image rootAt, α) (eA X) : ℂ)
  rw [← heval, hsum, Complex.ofReal_sum]
  simp only [Complex.real_smul]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The covering Lie isomorphism takes the coroot of a pulled-back
Cartan root to the canonical original coroot.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem coroot_comap_lieEquiv_of_root_values
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (α : a.root) :
    let b := a.comap r.toLieHom
    let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
    let : IsKilling ℝ Lhat := r.symm.isKilling
    ∀ (β : b.root) (_ : ∀ X : b, β.1 X = α.1 ⟨r (X : Lhat), X.property⟩),
      r ((IsKilling.coroot β.1 : b) : Lhat) = ((IsKilling.coroot α.1 : a) : L) := by
  dsimp only
  let b := a.comap r.toLieHom
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
  let : IsTriangularizable ℝ b Lhat := isTriangularizable_comap_lieEquiv r a
  let : IsKilling ℝ Lhat := r.symm.isKilling
  intro β hv
  have hα := a.isNonZero_coe_root α
  obtain ⟨T, E, F, ht, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hE' : r.symm E ∈ rootSpace b (β.1 : b → ℝ) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro X
    change ⁅(X : Lhat), r.symm E⁆ = β.1 X • r.symm E
    apply r.injective
    change r ⁅(X : Lhat), r.symm E⁆ = r (β.1 X • r.symm E)
    rw [r.map_lie, map_smul, r.apply_symm_apply]
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hE ⟨r (X : Lhat), X.property⟩).trans
      (congrArg (· • E) (hv X).symm)
  have hF' : r.symm F ∈ rootSpace b (-(β.1 : b → ℝ)) := by
    apply weightSpace_le_genWeightSpace
    apply (mem_weightSpace _ _).mpr
    intro X
    change ⁅(X : Lhat), r.symm F⁆ = (-β.1 X) • r.symm F
    apply r.injective
    change r ⁅(X : Lhat), r.symm F⁆ = r ((-β.1 X) • r.symm F)
    rw [r.map_lie, map_smul, r.apply_symm_apply]
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hF ⟨r (X : Lhat), X.property⟩).trans
      (congrArg (fun v : ℝ ↦ (-v) • F) (hv X).symm)
  have ht' : IsSl2Triple (r.symm T) (r.symm E) (r.symm F) :=
    ⟨fun hz ↦ ht.h_ne_zero (r.symm.injective (hz.trans r.symm.map_zero.symm)),
      by rw [← r.symm.map_lie, ht.lie_e_f],
      by rw [← r.symm.map_lie, ht.lie_h_e_nsmul, map_nsmul],
      by rw [← r.symm.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]⟩
  rw [← ht'.h_eq_coroot (b.isNonZero_coe_root β) hE' hF', r.apply_symm_apply]
  exact ht.h_eq_coroot hα hE hF

end Langlands.RealCoveringGroups
