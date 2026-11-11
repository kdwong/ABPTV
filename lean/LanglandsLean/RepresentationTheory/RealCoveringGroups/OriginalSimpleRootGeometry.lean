import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimpleRootHalfSum
import Mathlib.Tactic

/-!
# Original full-Cartan simple roots, half-sum and adjacent roots

Use the existing reduced crystallographic root system on the span of the
original roots. Evaluation on the original regular Cartan direction
constructs the base. The existing comparison identifies each original
normalized diagonal with its actual derived coroot. All conclusions are
then returned on the original full Cartan and original root set.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- The original prescribed positive system has its actual simple roots,
the exact original normalized coroot half-sum value, the full original
Cartan reflection formula, and both positive adjacent-root conclusions.
The original Cartan may have a nonzero central subspace.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_simple_roots_halfSum_and_strings
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0) :
    let roots := fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)
    let positive := {α : a.root | 0 < α.1 H₀}
    let ρ := (1 / 2 : ℝ) • ∑ β ∈ Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀),
      (β.1 : a →ₗ[ℝ] ℝ)
    ∃ Δ : Finset a.root,
      (∀ α : a.root, α ∈ Δ ↔ IsAddIndecomposable roots positive α) ∧
      (∀ α ∈ Δ, ρ ⟨φ α sl2H, hH α⟩ = 1 ∧
        ∀ X : a, ρ (X - α.1 X • (⟨φ α sl2H, hH α⟩ : a)) = ρ X - α.1 X) ∧
      ∀ α ∈ Δ, ∀ (β γ : a.root), 0 < β.1 H₀ → β ≠ α →
        ((γ.1 : a →ₗ[ℝ] ℝ) = (β.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ) →
          0 < γ.1 H₀ ∧ γ ≠ α) ∧
        ((γ.1 : a →ₗ[ℝ] ℝ) = (β.1 : a →ₗ[ℝ] ℝ) - (α.1 : a →ₗ[ℝ] ℝ) →
          0 < γ.1 H₀ ∧ γ ≠ α) := by
  classical
  dsimp only
  let D := derivedSeries ℝ L 1
  let c := a.comap D.incl
  let : c.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ c D := isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  let S : Set (Module.Dual ℝ a) := Set.range fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ)
  let U := Submodule.span ℝ S
  obtain ⟨q, hq, Q, hQrs, hQcr, hQred, hQroot, hQcoroot⟩ :=
    exists_rootSystem_on_ambientRootSpan a (LinearEquiv.refl ℝ a) S (by
      ext f
      simp [S])
  letI := hQrs
  letI := hQcr
  letI := hQred
  have hroot (α : a.root) : (Q.root α : Module.Dual ℝ a) = (α.1 : a →ₗ[ℝ] ℝ) := by
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using hQroot α
  let f : Module.Dual ℝ U := (Module.Dual.eval ℝ a H₀).comp U.subtype
  have heval (α : a.root) : f (Q.root α) = α.1 H₀ := by
    change (Q.root α : Module.Dual ℝ a) H₀ = α.1 H₀
    rw [hroot]
    rfl
  obtain ⟨b, hsupport, hpos⟩ := exists_rootBase_of_regular_real_functional Q f
    (fun α ↦ (heval α) ▸ hreg α)
  have hpositive (α : a.root) : b.IsPos α ↔ 0 < α.1 H₀ := by
    rw [hpos, heval]
  let Δ := b.support
  let ρU : U := (1 / 2 : ℝ) • ∑ β ∈ Finset.univ.filter b.IsPos, Q.root β
  let ρ : Module.Dual ℝ a := (1 / 2 : ℝ) •
    ∑ β ∈ Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀), (β.1 : a →ₗ[ℝ] ℝ)
  have hfilter : Finset.univ.filter b.IsPos =
      Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpositive]
  have hρ : (ρU : Module.Dual ℝ a) = ρ := by
    change U.subtype ((1 / 2 : ℝ) •
        ∑ β ∈ Finset.univ.filter b.IsPos, Q.root β) =
      (1 / 2 : ℝ) • ∑ β ∈ Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀),
        (β.1 : a →ₗ[ℝ] ℝ)
    rw [map_smul, map_sum, hfilter]
    simp only [Submodule.subtype_apply, hroot]
  have hsum (α β γ : a.root) :
      Q.root α = Q.root β + Q.root γ ↔
        (α.1 : a →ₗ[ℝ] ℝ) = (β.1 : a →ₗ[ℝ] ℝ) + (γ.1 : a →ₗ[ℝ] ℝ) := by
    constructor
    · intro h
      simpa only [Submodule.coe_add, hroot] using congrArg (fun x : U ↦ (x : Module.Dual ℝ a)) h
    · intro h
      apply Subtype.ext
      simpa only [Submodule.coe_add, hroot] using h
  have hrootne (α : a.root) : (α.1 : a →ₗ[ℝ] ℝ) ≠ 0 := by
    intro hz
    apply a.isNonZero_coe_root α
    exact congrArg DFunLike.coe hz
  have hsimple (α : a.root) : α ∈ Δ ↔
      IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
        {β : a.root | 0 < β.1 H₀} α := by
    have hb : α ∈ b.support ↔
        IsAddIndecomposable Q.root {β | 0 < f (Q.root β)} α := by
      change α ∈ (b.support : Set a.root) ↔ _
      rw [hsupport]
      rfl
    change α ∈ b.support ↔ _
    rw [hb]
    simp only [IsAddIndecomposable, Set.mem_setOf_eq, heval, hsum,
      Q.ne_zero, hrootne, false_or]
  refine ⟨Δ, hsimple, ?_, ?_⟩
  · intro α hα
    let Hα : c := IsKilling.coroot (q α).1
    have hdiag : φ α sl2H = (Hα.1 : L) :=
      ambientRootHom_H_eq_derived_coroot a ϑ ha α (q α) (hq α)
        (φ α) (hφ α) (hE α) (hτ α)
    have hHa : (⟨Hα.1.1, Hα.2⟩ : a) = ⟨φ α sl2H, hH α⟩ :=
      Subtype.ext hdiag.symm
    have he : Q.coroot' α ρU = ρ ⟨φ α sl2H, hH α⟩ := by
      have he' := hQcoroot α ρU
      change Q.coroot' α ρU = (ρU : Module.Dual ℝ a) ⟨Hα.1.1, Hα.2⟩ at he'
      simpa only [hρ, hHa] using he'
    have hhalf : ρ ⟨φ α sl2H, hH α⟩ = 1 := by
      rw [← he]
      exact simple_coroot_halfSum Q b α hα
    refine ⟨hhalf, ?_⟩
    intro X
    rw [map_sub, map_smul, hhalf, smul_eq_mul, mul_one]
  · intro α hα β γ hβ hβα
    have hβpos : b.IsPos β := (hpositive β).mpr hβ
    constructor
    · intro hγ
      have hk : Q.root γ = Q.root β + Q.root α := (hsum γ β α).mpr hγ
      obtain ⟨hp, hne⟩ := positive_root_add_simple_other Q b α β γ hα hβpos hβα hk
      exact ⟨(hpositive γ).mp hp, hne⟩
    · intro hγ
      have hk : Q.root γ = Q.root β - Q.root α := by
        apply Subtype.ext
        simpa only [Submodule.coe_sub, hroot] using hγ
      obtain ⟨hp, hne⟩ := positive_root_sub_simple_other Q b α β γ hα hβpos hβα hk
      exact ⟨(hpositive γ).mp hp, hne⟩

end Langlands.RealCoveringGroups
