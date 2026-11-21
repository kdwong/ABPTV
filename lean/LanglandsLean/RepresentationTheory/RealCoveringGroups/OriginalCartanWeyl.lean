import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedRootEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalInducingParameterWeylAction

/-!
# Weyl orbits of the original inducing parameters

Restriction to real Cartan tensors intertwines corresponding root
reflections and identifies the two orbit relations.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {Lhat L A : Type*} [LieRing Lhat] [LieAlgebra ℝ Lhat]
  [AddCommGroup A] [Module ℝ A]

/-- The real Cartan is included by the tensor with one.

Blueprint: unitary_shimura.infinitesimal_character
-/
def realTensorCartanInclusion (b : LieSubalgebra ℝ Lhat) :
    b →ₗ[ℝ] complexifiedLieSubalgebra b :=
  ((TensorProduct.mk ℝ ℂ Lhat 1).comp b.incl.toLinearMap).codRestrict
    ((complexifiedLieSubalgebra b).toSubmodule.restrictScalars ℝ)
    (fun X ↦ ⟨(1 : ℂ) ⊗ₜ[ℝ] X, rfl⟩)

/-- The inclusion has the usual tensor value in the ambient complexification.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem realTensorCartanInclusion_coe (b : LieSubalgebra ℝ Lhat) (X : b) :
    (realTensorCartanInclusion b X : ℂ ⊗[ℝ] Lhat) = 1 ⊗ₜ[ℝ] (X : Lhat) := rfl

/-- Restrict a complex Cartan weight to the original real inducing coordinates.

Blueprint: unitary_shimura.infinitesimal_character
-/
def complexifiedCartanParameterRestriction
    (b : LieSubalgebra ℝ Lhat) (eA : b ≃ₗ[ℝ] A)
    (ξ : Module.Dual ℂ (complexifiedLieSubalgebra b)) : A →ₗ[ℝ] ℂ :=
  (ξ.restrictScalars ℝ).comp ((realTensorCartanInclusion b).comp eA.symm.toLinearMap)

set_option backward.isDefEq.respectTransparency false in
/-- The original inducing coordinates determine the complex Cartan weight.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem complexifiedCartanParameterRestriction_injective
    (b : LieSubalgebra ℝ Lhat) (eA : b ≃ₗ[ℝ] A) :
    Function.Injective (complexifiedCartanParameterRestriction b eA) := by
  intro ξ ψ he
  apply sub_eq_zero.mp
  apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul b
  intro X hX
  have h := DFunLike.congr_fun he (eA X)
  change ξ (realTensorCartanInclusion b (eA.symm (eA X))) =
    ψ (realTensorCartanInclusion b (eA.symm (eA X))) at h
  rw [eA.symm_apply_apply] at h
  have hx : realTensorCartanInclusion b X = ⟨_, hX⟩ := Subtype.ext (realTensorCartanInclusion_coe b X)
  rw [hx] at h
  exact sub_eq_zero.mpr h

variable [FiniteDimensional ℝ Lhat] [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Restriction identifies the complex and original inducing Weyl orbits.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem complexifiedCartanWeylOrbit_iff_originalParameterWeylOrbit
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L]
    (eA : a.comap r.toLieHom ≃ₗ[ℝ] A) (c : A ≃ₗ[ℝ] a)
    (hcoords : ∀ X : a.comap r.toLieHom, (c (eA X) : L) = r (X : Lhat)) :
    let b := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra b
    let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℝ Lhat := r.symm.isKilling
    let : IsKilling ℂ (ℂ ⊗[ℝ] Lhat) := isKilling_complexification
    let P := IsKilling.rootSystem a
    let Q := IsKilling.rootSystem h
    let : MulAction P.weylGroup (A →ₗ[ℝ] ℂ) := originalComplexInducingParameterAction a c.symm
    ∀ ξ ψ : Module.Dual ℂ h,
      (∃ w : Q.weylGroup, ξ = RootPairing.Equiv.weightHom Q w.1 ψ) ↔
      (∃ w : P.weylGroup, complexifiedCartanParameterRestriction b eA ξ =
        w • complexifiedCartanParameterRestriction b eA ψ) := by
  dsimp only
  let b := a.comap r.toLieHom
  let h := complexifiedLieSubalgebra b
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
  let : IsTriangularizable ℝ b Lhat := isTriangularizable_comap_lieEquiv r a
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let : IsKilling ℝ Lhat := r.symm.isKilling
  let : IsKilling ℂ (ℂ ⊗[ℝ] Lhat) := isKilling_complexification
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem h
  let : MulAction P.weylGroup (A →ₗ[ℝ] ℂ) := originalComplexInducingParameterAction a c.symm
  let J := realTensorCartanInclusion b
  let F := complexifiedCartanParameterRestriction b eA
  obtain ⟨e₁, hv₁, _⟩ := exists_rootEquiv_comap_lieEquiv r a
  obtain ⟨e₂, hv₂, hc₂⟩ := exists_rootEquiv_complexifiedSplitCartan b
  let e : a.root ≃ h.root := e₁.trans e₂
  have hval (α : a.root) (X : b) : (e α).1 (J X) = (α.1 (c (eA X)) : ℂ) := by
    change (e₂ (e₁ α)).1 (J X) = _
    rw [hv₂ (e₁ α) X (J X) (realTensorCartanInclusion_coe b X), hv₁]
    exact congrArg (fun Y : a ↦ (α.1 Y : ℂ)) (Subtype.ext (hcoords X).symm)
  have hcor (α : a.root) : IsKilling.coroot (e α).1 =
      J (eA.symm (c.symm (IsKilling.coroot α.1))) := by
    let X := IsKilling.coroot (e₁ α).1
    have he : c (eA X) = IsKilling.coroot α.1 := Subtype.ext <|
      (hcoords X).trans (coroot_comap_lieEquiv_of_root_values r a α (e₁ α) (hv₁ α))
    have hx : eA.symm (c.symm (IsKilling.coroot α.1)) = X := by
      rw [← he, c.symm_apply_apply, eA.symm_apply_apply]
    rw [hx]
    apply Subtype.ext
    exact (hc₂ (e₁ α)).trans (realTensorCartanInclusion_coe b X).symm
  have href (α : a.root) (ξ : Module.Dual ℂ h) :
      F (RootPairing.Equiv.weightHom Q (RootPairing.Equiv.reflection Q (e α)) ξ) =
        RootPairing.weylGroup.ofIdx P α • F ξ := by
    rw [originalComplexInducingParameterAction_reflection a c.symm]
    ext x
    change ((RootPairing.Equiv.reflection Q (e α)).weightEquiv Q Q ξ) (J (eA.symm x)) =
      ξ (J (eA.symm x)) - ξ (J (eA.symm (c.symm (IsKilling.coroot α.1)))) * (α.1 (c x) : ℂ)
    rw [RootPairing.Equiv.reflection_weightEquiv, Q.reflection_apply]
    change ξ (J (eA.symm x)) - ξ (IsKilling.coroot (e α).1) * (e α).1 (J (eA.symm x)) = _
    rw [hcor α, hval, eA.apply_symm_apply]
  have hcToR (w : Q.weylGroup) : ∃ v : P.weylGroup, ∀ ξ : Module.Dual ℂ h,
      F (RootPairing.Equiv.weightHom Q w.1 ξ) = v • F ξ := by
    refine RootPairing.weylGroup.induction Q (pred := fun w _ ↦
      ∃ v : P.weylGroup, ∀ ξ : Module.Dual ℂ h, F (RootPairing.Equiv.weightHom Q w ξ) = v • F ξ)
      ?_ ?_ ?_ w.2
    · intro β
      obtain ⟨α, rfl⟩ := e.surjective β
      exact ⟨_, href α⟩
    · exact ⟨1, fun ξ ↦ by simp⟩
    · intro u v _ _ hu hv
      obtain ⟨u', hu⟩ := hu
      obtain ⟨v', hv⟩ := hv
      exact ⟨u' * v', fun ξ ↦ by rw [map_mul, LinearEquiv.mul_apply, hu, hv, mul_smul]⟩
  have hRToC (w : P.weylGroup) : ∃ v : Q.weylGroup, ∀ ξ : Module.Dual ℂ h,
      F (RootPairing.Equiv.weightHom Q v.1 ξ) = w • F ξ := by
    let pred (w : RootPairing.Aut P) (hw : w ∈ P.weylGroup) :=
      ∃ v : Q.weylGroup, ∀ ξ : Module.Dual ℂ h,
        F (RootPairing.Equiv.weightHom Q v.1 ξ) = (⟨w, hw⟩ : P.weylGroup) • F ξ
    refine RootPairing.weylGroup.induction P (pred := pred) ?_ ?_ ?_ w.2
    · intro α
      exact ⟨RootPairing.weylGroup.ofIdx Q (e α), href α⟩
    · change ∃ v : Q.weylGroup, ∀ ξ : Module.Dual ℂ h,
        F (RootPairing.Equiv.weightHom Q v.1 ξ) = (1 : P.weylGroup) • F ξ
      exact ⟨1, fun ξ ↦ by simp⟩
    · intro u v hu hv hu' hv'
      obtain ⟨u', hu'⟩ := hu'
      obtain ⟨v', hv'⟩ := hv'
      refine ⟨u' * v', fun ξ ↦ ?_⟩
      change F (RootPairing.Equiv.weightHom Q (u'.1 * v'.1) ξ) =
        ((⟨u, hu⟩ : P.weylGroup) * (⟨v, hv⟩ : P.weylGroup)) • F ξ
      rw [map_mul, LinearEquiv.mul_apply, hu', hv', mul_smul]
  intro ξ ψ
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := hcToR w
    exact ⟨v, hv ψ⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := hRToC w
    exact ⟨v, complexifiedCartanParameterRestriction_injective b eA (hw.trans (hv ψ).symm)⟩

end Langlands.RealCoveringGroups
