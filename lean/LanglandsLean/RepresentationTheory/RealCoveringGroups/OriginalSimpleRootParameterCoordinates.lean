import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootGeometry
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic

/-!
# Original simple-root normalized parameters in the actual Cartan coordinates

The original normalized diagonal equals its canonical actual derived
coroot. The original positive-root Finset is transported by the actual
original Cartan coordinate equivalence. The existing ordinary reflection
then gives the exact original dual parameter and the two exact integral
normalized exponents, including full original central directions.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The original root evaluates to two on the actual original normalized
diagonal, by its canonical actual derived-coroot comparison.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalized_root_cartan_pairing_two
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) (hH : φ sl2H ∈ a)
    (hE : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    α.1 ⟨φ sl2H, hH⟩ = 2 := by
  let D := derivedSeries ℝ L 1
  let c := a.comap D.incl
  let : c.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ c D := isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan a
  let Hα : c := IsKilling.coroot (q α).1
  have hdiag : φ sl2H = (Hα.1 : L) :=
    ambientRootHom_H_eq_derived_coroot a ϑ ha α (q α) (hq α) φ hφ hE hτ
  have hHa : (⟨Hα.1.1, Hα.2⟩ : a) = ⟨φ sl2H, hH⟩ := Subtype.ext hdiag.symm
  have h : (q α).1 Hα = 2 :=
    IsKilling.root_apply_coroot (c.isNonZero_coe_root (q α))
  rw [hq α Hα, hHa] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
set_option maxHeartbeats 5800000 in
/-- In the same actual original inducing Cartan coordinates, derive
the original simple-root half-sum, exact ordinary dual reflection, reversal
of a root-normal complex parameter line, and both exact odd-parameter
normalized exponents. No normalization identity is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_simple_root_normalized_parameter_coordinates
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0)
    (c₀ : a ≃ₗ[ℝ] A) (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α) :
    let positive := Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)
    let roots := positive.image (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let αC := (Algebra.linearMap ℝ ℂ).comp αA
    ∃ htwo : αA Hα = 2,
      ρ Hα = 1 ∧
      (∀ ν : A →ₗ[ℝ] ℂ,
        ν.comp (Module.reflection htwo).toLinearMap = ν - ν Hα • αC) ∧
      let «λ» := (1 / 2 : ℝ) • αC
      «λ» Hα = 1 ∧ ∀ (ν₀ : A →ₗ[ℝ] ℂ), ν₀ Hα = 0 →
        (∀ z : ℂ, (ν₀ + z • «λ»).comp (Module.reflection htwo).toLinearMap =
          ν₀ - z • «λ») ∧
        ∀ n : ℕ,
          ((ν₀ + ((2 * n + 1 : ℕ) : ℂ) • «λ») + ρ) Hα = ((2 * n + 2 : ℕ) : ℂ) ∧
          ((ν₀ - ((2 * n + 1 : ℕ) : ℂ) • «λ») + ρ) Hα = -((2 * n : ℕ) : ℂ) := by
  classical
  dsimp only
  let positive := Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)
  let roots := positive.image (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β)
  let Hα := c₀ ⟨φ α sl2H, hH α⟩
  let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
  let αC := (Algebra.linearMap ℝ ℂ).comp αA
  have hinj : Function.Injective
      (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap) := by
    intro β γ h
    apply Subtype.ext
    apply Weight.ext
    intro X
    have hx := DFunLike.congr_fun h (c₀ X)
    change β.1 (c₀.symm (c₀ X)) = γ.1 (c₀.symm (c₀ X)) at hx
    simpa only [LinearEquiv.symm_apply_apply] using hx
  have hsum (X : a) : (∑ β ∈ roots, β) (c₀ X) = ∑ β ∈ positive, β.1 X := by
    rw [LinearMap.sum_apply, Finset.sum_image hinj.injOn]
    apply Finset.sum_congr rfl
    intro β _
    change β.1 (c₀.symm (c₀ X)) = β.1 X
    rw [c₀.symm_apply_apply]
  have htransport (X : a) : ρ (c₀ X) =
      (((1 / 2 : ℝ) • ∑ β ∈ positive, (β.1 : a →ₗ[ℝ] ℝ)) X : ℂ) := by
    simp only [ρ, LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply]
    rw [hsum]
    simp only [LinearMap.sum_apply, Weight.toLinear_apply, smul_eq_mul, Complex.real_smul,
      Complex.coe_algebraMap]
    push_cast
    ring
  obtain ⟨Δ, hΔ, hhalf, _⟩ := exists_original_simple_roots_halfSum_and_strings
    a ϑ ha φ hφ hH hE hτ H₀ hreg
  have hαΔ : α ∈ Δ := (hΔ α).mpr hSimple
  have hρ : ρ Hα = 1 := by
    rw [htransport]
    exact_mod_cast (hhalf α hαΔ).1
  have htwo : αA Hα = 2 := by
    change α.1 (c₀.symm (c₀ ⟨φ α sl2H, hH α⟩)) = 2
    rw [c₀.symm_apply_apply]
    exact original_normalized_root_cartan_pairing_two a ϑ ha α
      (φ α) (hφ α) (hH α) (hE α) (hτ α)
  have hreflect (ν : A →ₗ[ℝ] ℂ) :
      ν.comp (Module.reflection htwo).toLinearMap = ν - ν Hα • αC := by
    ext X
    change ν ((Module.reflection htwo) X) = ν X - ν Hα * (αA X : ℂ)
    rw [Module.reflection_apply, map_sub, map_smul]
    simp only [Algebra.smul_def, Complex.coe_algebraMap]
    ring
  let «λ» := (1 / 2 : ℝ) • αC
  have «hλ» : «λ» Hα = 1 := by
    change ((1 / 2 : ℝ) : ℂ) * (αA Hα : ℂ) = 1
    rw [htwo]
    norm_num
  refine ⟨htwo, hρ, hreflect, «hλ», ?_⟩
  intro ν₀ hν₀
  change ν₀ Hα = 0 at hν₀
  constructor
  · intro z
    rw [hreflect]
    ext X
    change ν₀ X + z * «λ» X - (ν₀ Hα + z * «λ» Hα) * αC X =
      ν₀ X - z * «λ» X
    rw [hν₀, «hλ»]
    simp only [«λ», LinearMap.smul_apply, Complex.real_smul]
    push_cast
    ring
  · intro n
    change ((ν₀ + ((2 * n + 1 : ℕ) : ℂ) • «λ») + ρ) Hα =
        ((2 * n + 2 : ℕ) : ℂ) ∧
      ((ν₀ - ((2 * n + 1 : ℕ) : ℂ) • «λ») + ρ) Hα = -((2 * n : ℕ) : ℂ)
    constructor <;>
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        hν₀, «hλ», hρ, smul_eq_mul, mul_one, zero_add, zero_sub] <;>
      push_cast <;> ring

end Langlands.RealCoveringGroups
