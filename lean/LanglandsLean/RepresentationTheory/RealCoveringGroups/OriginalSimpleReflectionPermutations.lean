import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSimpleReflectionChambers
import Mathlib.Tactic

/-!
# Original full-Cartan simple reflections and their root permutations

The existing root-span root system supplies the ordinary reflection
permutation. Its original canonical-coroot comparison proves the exact
pairing identity on the full original Cartan. Its base supplies the
positive-root permutation and the positivity implication from simple
roots. The centre has not been divided out.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
/-- The actual simple reflections on the full original Cartan have the
root permutation and sign properties needed for finite chamber descent.
Their pointwise formula uses the same original normalized diagonals.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_simple_reflection_permutation_data
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ X : a, ϑ (X : L) = -(X : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ α : a.root, α.1 H₀ ≠ 0) :
    let positive := Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)
    ∃ (Δ : Finset a.root) (s : {α : a.root // α ∈ Δ} → a ≃ₗ[ℝ] a)
      (p : {α : a.root // α ∈ Δ} → Equiv.Perm a.root),
      (∀ α : a.root, α ∈ Δ ↔ IsAddIndecomposable
        (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ)) {β : a.root | 0 < β.1 H₀} α) ∧
      Δ ⊆ positive ∧
      (∀ i, Function.Involutive (p i)) ∧
      (∀ i β X, β.1 (s i X) = (p i β).1 X) ∧
      (∀ (i : {α : a.root // α ∈ Δ}) X, i.1.1 (s i X) = -i.1.1 X) ∧
      (∀ i β, β ∈ positive → β ≠ i.1 → p i β ∈ positive ∧ p i β ≠ i.1) ∧
      (∀ X : a, (∀ i ∈ Δ, 0 < i.1 X) → ∀ β ∈ positive, 0 < β.1 X) ∧
      ∀ i X, s i X = X - i.1.1 X • (⟨φ i.1 sl2H, hH i.1⟩ : a) := by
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
  let positive := Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)
  have hsum (α β γ : a.root) :
      Q.root α = Q.root β + Q.root γ ↔
        (α.1 : a →ₗ[ℝ] ℝ) = (β.1 : a →ₗ[ℝ] ℝ) + (γ.1 : a →ₗ[ℝ] ℝ) := by
    constructor
    · intro h
      simpa only [Submodule.coe_add, hroot] using
        congrArg (fun x : U ↦ (x : Module.Dual ℝ a)) h
    · intro h
      apply Subtype.ext
      simpa only [Submodule.coe_add, hroot] using h
  have hrootne (α : a.root) : (α.1 : a →ₗ[ℝ] ℝ) ≠ 0 := by
    intro hz
    apply a.isNonZero_coe_root α
    exact congrArg DFunLike.coe hz
  have hsimple (α : a.root) : α ∈ Δ ↔ IsAddIndecomposable
      (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ)) {β : a.root | 0 < β.1 H₀} α := by
    have hb : α ∈ b.support ↔
        IsAddIndecomposable Q.root {β | 0 < f (Q.root β)} α := by
      change α ∈ (b.support : Set a.root) ↔ _
      rw [hsupport]
      rfl
    change α ∈ b.support ↔ _
    rw [hb]
    simp only [IsAddIndecomposable, Set.mem_setOf_eq, heval, hsum,
      Q.ne_zero, hrootne, false_or]
  have hcoroot (i β : a.root) :
      Q.coroot' i (Q.root β) = β.1 (⟨φ i sl2H, hH i⟩ : a) := by
    let Hi : c := IsKilling.coroot (q i).1
    have hdiag : φ i sl2H = (Hi.1 : L) :=
      ambientRootHom_H_eq_derived_coroot a ϑ ha i (q i) (hq i)
        (φ i) (hφ i) (hE i) (hτ i)
    have hHi : (⟨Hi.1.1, Hi.2⟩ : a) = ⟨φ i sl2H, hH i⟩ :=
      Subtype.ext hdiag.symm
    have h := hQcoroot i (Q.root β)
    change Q.coroot' i (Q.root β) =
      (Q.root β : Module.Dual ℝ a) ⟨Hi.1.1, Hi.2⟩ at h
    simpa only [hroot, hHi, Weight.toLinear_apply] using h
  have htwo (i : a.root) : (i.1 : a →ₗ[ℝ] ℝ) ⟨φ i sl2H, hH i⟩ = 2 :=
    original_normalized_root_cartan_pairing_two a ϑ ha i
      (φ i) (hφ i) (hH i) (hE i) (hτ i)
  let s : {i : a.root // i ∈ Δ} → a ≃ₗ[ℝ] a := fun i ↦ Module.reflection (htwo i.1)
  let p : {i : a.root // i ∈ Δ} → Equiv.Perm a.root := fun i ↦ Q.reflectionPerm i.1
  have hs (i : {i : a.root // i ∈ Δ}) (X : a) :
      s i X = X - i.1.1 X • (⟨φ i.1 sl2H, hH i.1⟩ : a) :=
    Module.reflection_apply X (htwo i.1)
  have hpair (i : {i : a.root // i ∈ Δ}) (β : a.root) (X : a) :
      β.1 (s i X) = (p i β).1 X := by
    have h := congrArg (fun u : U ↦ (u : Module.Dual ℝ a) X)
      (Q.root_reflectionPerm i.1 β)
    rw [Q.reflection_apply] at h
    simp only [Submodule.coe_sub, Submodule.coe_smul, hroot, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hcoroot] at h
    rw [hs, map_sub, map_smul, smul_eq_mul]
    change β.1 X - i.1.1 X * β.1 (⟨φ i.1 sl2H, hH i.1⟩ : a) = _
    simpa only [p, mul_comm, Weight.toLinear_apply] using h.symm
  refine ⟨Δ, s, p, hsimple, ?_, ?_, hpair, ?_, ?_, ?_, hs⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hpositive i).mp (b.isPos_of_mem_support hi)⟩
  · intro i β
    exact Q.reflectionPerm_self i.1 β
  · intro i X
    simp only [Weight.toLinear_apply] at htwo
    rw [hs, map_sub, map_smul, htwo]
    change i.1.1 X - i.1.1 X * 2 = -i.1.1 X
    ring
  · intro i β hβ hβi
    have hβpos : b.IsPos β := (hpositive β).mpr (Finset.mem_filter.mp hβ).2
    have hnew : b.IsPos (p i β) := hβpos.reflectionPerm i.property hβi
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpositive _).mp hnew⟩, ?_⟩
    intro heq
    have hβeq : β = Q.reflectionPerm i.1 i.1 :=
      (Q.reflectionPerm_self i.1 β).symm.trans (congrArg (Q.reflectionPerm i.1) heq)
    have hneg : ¬ b.IsPos (Q.reflectionPerm i.1 i.1) := by
      have hh := b.height_reflectionPerm_self i.1
      change b.height (Q.reflectionPerm i.1 i.1) = -b.height i.1 at hh
      rw [b.isPos_iff, hh, b.height_one_of_mem_support i.property]
      norm_num
    exact hneg (hβeq ▸ hβpos)
  · intro X hX β hβ
    let fX : Module.Dual ℝ U := (Module.Dual.eval ℝ a X).comp U.subtype
    have hfX (i : a.root) : fX (Q.root i) = i.1 X := by
      change (Q.root i : Module.Dual ℝ a) X = i.1 X
      rw [hroot]
      rfl
    have hsign := rootBase_isPos_iff_of_positive_on_support Q b fX
      (fun i hi ↦ by rw [hfX]; exact hX i hi) β
    rw [hfX] at hsign
    exact hsign.mp ((hpositive β).mpr (Finset.mem_filter.mp hβ).2)

end Langlands.RealCoveringGroups
