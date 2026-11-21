import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison

/-! # The normalized rank-one Lie homomorphisms of the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The original rank-one Lie homomorphism restricts to the Levi with its
original root and Cartan equations. Its diagonal generator identifies the
intrinsic coroot in the derived Levi with the original ambient coroot.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_normalizedRankOneLieHom_imaginaryParameterLevi
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J] [HasCentralRadical ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ)
    (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b J]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : ∀ x : a, θ (x : L) = -(x : L))
    (θJ : J ≃ₗ⁅ℝ⁆ J) (hθJ : ∀ x : J, d (θJ x) = θ (d x))
    (α : a.root) (hα : (ν (IsKilling.coroot α.1)).im = 0)
    (β : b.root) (hβ : ∀ x : b, β.1 x = α.1 (e x))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0)
    (hE : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = θ (φ X)) :
    let D := derivedSeries ℝ J 1
    let c := b.comap D.incl
    let : c.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∃ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ J,
      (∀ X, d (ψ X) = φ X) ∧ ψ ≠ 0 ∧ ψ sl2H ∈ b ∧
      ψ sl2E ∈ weightSpace J (β.1 : b → ℝ) ∧
      (∀ X, ψ (sl2NegativeTranspose X) = θJ (ψ X)) ∧
      ∃ γ : c.root, (∀ x : c, γ.1 x = β.1 ⟨x.1.1, x.2⟩) ∧
        ψ sl2H = ((IsKilling.coroot γ.1 : D) : J) ∧
        d ((IsKilling.coroot γ.1 : D) : J) = (IsKilling.coroot α.1 : L) := by
  intro D c _ _
  let q := LieEquiv.ofInjective d hdi
  have hF := cartan_root_hom_F_mem_rootSpace a θ hθ α φ hE hτ
  have hmem (X : SpecialLinear.sl (Fin 2) ℝ) : φ X ∈ d.range := by
    change φ X ∈ d.toLinearMap.range
    rw [hd]
    exact sl2_image_mem_imaginaryParameterCentralizer a ν α hα φ
      (weightSpace_le_genWeightSpace L _ hE) hF X
  let f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ d.range :=
    { toFun := fun X ↦ ⟨φ X, hmem X⟩
      map_add' := fun X Y ↦ Subtype.ext (φ.map_add X Y)
      map_smul' := fun s X ↦ Subtype.ext (φ.map_smul s X)
      map_lie' := fun {X Y} ↦ Subtype.ext (φ.map_lie X Y) }
  let ψ := q.symm.toLieHom.comp f
  have hψ (X : SpecialLinear.sl (Fin 2) ℝ) : d (ψ X) = φ X :=
    congrArg Subtype.val (q.apply_symm_apply (f X))
  have hn : ψ ≠ 0 := by
    intro h
    apply hφ
    apply LieHom.ext
    intro X
    rw [← hψ X, h]
    exact d.map_zero
  have hH : φ sl2H = (IsKilling.coroot α.1 : L) :=
    cartan_root_hom_H_eq_coroot a θ hθ α φ hφ hE hτ
  have hHb : ψ sl2H ∈ b := by
    let x := e.symm (IsKilling.coroot α.1)
    have hx : ψ sl2H = (x : J) := by
      apply hdi
      rw [hψ, hH, he, e.apply_symm_apply]
    rw [hx]
    exact x.property
  have hEb : ψ sl2E ∈ weightSpace J (β.1 : b → ℝ) := by
    have hfun : (fun x : b ↦ α.1 (e x)) = (β.1 : b → ℝ) :=
      funext fun x ↦ (hβ x).symm
    rw [← hfun]
    exact (mem_weightSpace_iff_of_imaginaryLevi_differential a d hdi b e he
      (α.1 : a → ℝ) (ψ sl2E)).mp ((hψ sl2E).symm ▸ hE)
  have hτb (X : SpecialLinear.sl (Fin 2) ℝ) :
      ψ (sl2NegativeTranspose X) = θJ (ψ X) := by
    apply hdi
    rw [hψ, hθJ, hψ, hτ]
  have hθb (x : b) : θJ (x : J) = -(x : J) := by
    apply hdi
    rw [hθJ, map_neg, he, hθ]
  obtain ⟨γ, hγ⟩ := exists_root_comap_derivedSeries b β
  have hcor : ψ sl2H = ((IsKilling.coroot γ.1 : D) : J) :=
    ambientRootHom_H_eq_derived_coroot b θJ hθb β γ hγ ψ hn hEb hτb
  exact ⟨ψ, hψ, hn, hHb, hEb, hτb, γ, hγ, hcor, hcor ▸ (hψ sl2H).trans hH⟩

/-- The original reflection of a parameter commutes with pullback to the
Levi Cartan when the root and coroot agree under the Cartan isomorphism.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryParameterLevi_reflectedParameter_comp
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing J] [LieAlgebra ℝ J]
    (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ J) (e : b ≃ₗ⁅ℝ⁆ a)
    (α : a →ₗ[ℝ] ℝ) (β : b →ₗ[ℝ] ℝ) (hβ : ∀ x : b, β x = α (e x))
    (Hα : a) (Hβ : b) (hH : e Hβ = Hα) (ξ : a →ₗ[ℝ] ℂ) :
    let ξb := ξ.comp e.toLinearMap
    let αC := (Algebra.linearMap ℝ ℂ).comp α
    let βC := (Algebra.linearMap ℝ ℂ).comp β
    (ξ - ξ Hα • αC).comp e.toLinearMap = ξb - ξb Hβ • βC := by
  intro ξb αC βC
  ext x
  change ξ (e x) - ξ Hα * (Algebra.linearMap ℝ ℂ) (α (e x)) =
    ξ (e x) - ξ (e Hβ) * (Algebra.linearMap ℝ ℂ) (β x)
  rw [hH, hβ]

end Langlands.RealCoveringGroups
