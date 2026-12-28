import LanglandsLean.RepresentationTheory.HarishChandra.Induction.OriginalNormalizedInducingDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.OriginalSimpleRootGeometry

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

namespace Langlands.RealCoveringGroups

/-!
## Original normalized inducing differentials on the full positive-root sum

The actual original Borel image supplies tangent preimages of the actual
original Cartan regular direction and every original positive root space.
The original logarithm differential annihilates brackets and hence those
nonzero generalized root tangents. The actual original normalized left
differential, and the original Lie identity evaluation, therefore vanish.
-/

section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

local instance originalRootFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero homomorphism from the original real matrix sl2 has an
actual nonzero upper-root vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem sl2Hom_upper_ne_zero_of_ne_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L) (hφ : φ ≠ 0) : φ sl2E ≠ 0 :=
  (sl2Hom_imageTriple φ hφ).e_ne_zero


section OriginalPositive

variable {E H EB HB G A M D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group M] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  (B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B]
  (hB : ContMDiff IB I ∞ (B.subtype : B → G))
  (R : G →* Dˣ) (hR : ContMDiff I 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
  (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)]
  (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
  (hBimage : (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀},
        (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
  (m : B →* M) (logA : B →* Multiplicative A)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
  (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)

set_option quotPrecheck false in
local notation "N" => (⨆ β : {β : a.root // 0 < β.1 H₀},
  (rootSpace a (β.1.1 : a → ℝ)).toSubmodule)
local notation "P" => normalizedPrincipalSeries I B K m logA
  (Representation.trivial ℂ M ℂ) roots ν

include hB hR hRi hreg hBimage hlog

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- The actual original normalized left inducing differential vanishes
on the full original positive generalized root sum at every original
group point. Original logarithm vanishing is derived from brackets.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_positiveRootSum_differential_zero
    (f : (P).toSubmodule) (X : GroupLieAlgebra I G) (hX : X ∈ N) (g : G) :
    mfderiv I 𝓘(ℝ, ℂ) (fun h : G ↦ f.val.val (h * g)) 1 X = 0 := by
  classical
  let j := LieGroups.homLieHom (I := IB) (J := I) B.subtype hB
  let Dlog : GroupLieAlgebra IB B →ₗ[ℝ] A :=
    (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1).toLinearMap
  have hja : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hN : N ≤ j.toLinearMap.range := by rw [hja]; exact le_sup_right
  have hHmem : (H₀ : GroupLieAlgebra I G) ∈ j.toLinearMap.range := by
    rw [hja]
    exact (le_sup_left : a.toSubmodule ≤ a.toSubmodule ⊔ N) H₀.property
  obtain ⟨Y₀, hY₀⟩ := hHmem
  change j Y₀ = (H₀ : GroupLieAlgebra I G) at hY₀
  let RB := R.comp B.subtype
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hB
  have hRBi : Function.Injective RB := hRi.comp Subtype.val_injective
  let : Finite RB.ker := by rw [MonoidHom.ker_eq_bot RB hRBi]; infer_instance
  have hRBd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, D)) RB) := injective_mfderiv_of_finite_ker RB hRB
  have hj : Function.Injective j := by
    intro Y Z hYZ
    apply hRBd
    change (LieGroups.homLieHom RB hRB) Y = (LieGroups.homLieHom RB hRB) Z
    have hcomp := LieGroups.homLieHom_comp B.subtype R hB hR
    rw [hcomp]
    exact congrArg (LieGroups.homLieHom R hR) hYZ
  have hDlog (Y Z : GroupLieAlgebra IB B) : Dlog ⁅Y, Z⁆ = 0 :=
    vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog Y Z
  let l : GroupLieAlgebra I G →L[ℝ] ℂ :=
    mfderiv I 𝓘(ℝ, ℂ) (fun h : G ↦ f.val.val (h * g)) 1
  have hker : N ≤ l.toLinearMap.ker := by
    refine iSup_le fun β ↦ ?_
    intro Z hZ
    have hZN : Z ∈ N :=
      (le_iSup_of_le β le_rfl : (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ N) hZ
    obtain ⟨YB, hYB⟩ := hN hZN
    change j YB = Z at hYB
    have hYroot : j YB ∈ rootSpace a (β.1.1 : a → ℝ) := hYB.symm ▸ hZ
    have hz := linearCharacter_eq_zero_of_ambient_rootSpace Dlog hDlog j hj
      a H₀ Y₀ hY₀ (β.1.1 : a → ℝ) (hreg β.1) YB hYroot
    have hd := original_normalizedInducing_left_differential I B K IB hB
      m logA hlog roots ν f YB g
    change l (j YB) =
      (ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β))
        (Dlog YB) * f.val.val g at hd
    rw [hYB, hz, map_zero, zero_mul] at hd
    exact hd
  exact hker hX

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized principal-series Lie action at the original
identity vanishes on the full actual original positive-root sum.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_positiveRootSum_identity_zero
    (f : (P).toSubmodule) (X : GroupLieAlgebra I G) (hX : X ∈ N) :
    (normalizedPrincipalSeriesLieAction I B K m logA (Representation.trivial ℂ M ℂ)
      roots ν (1 ⊗ₜ[ℝ] X) f).val.val (1 : G) = 0 := by
  let f' : (smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype
      (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ)
        roots ν)).toSubmodule := f
  have heval := differentiatedInducedAction_tmul_apply (I := I) K.subtype B.subtype
    (normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν)
      (1 : ℂ) X f' (1 : G)
  change (normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots ν (1 ⊗ₜ[ℝ] X) f).val.val (1 : G) =
      (1 : ℂ) • rightTranslationDerivative I X f.val.val (1 : G) at heval
  rw [one_smul] at heval
  apply heval.trans
  change mfderiv I 𝓘(ℝ, ℂ) (fun t : G ↦ f.val.val (1 * t)) 1 X = 0
  have hfun : (fun t : G ↦ f.val.val (1 * t)) = (fun t : G ↦ f.val.val (t * 1)) := by
    funext t
    rw [one_mul, mul_one]
  rw [hfun]
  exact
    original_normalizedPrincipalSeries_positiveRootSum_differential_zero I B K IB hB
      R hR hRi a H₀ hreg hBimage m logA hlog roots ν f X hX (1 : G)

end OriginalPositive

end

open LieAlgebra LieModule Langlands.RootData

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The Borel tangent space separates into the coroot, the selected
positive root, the kernel of that root on the Cartan, and the other
positive root spaces.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_borel_rank_one_decomposition
    {L U : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] [AddCommGroup U] [Module ℝ U]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H₀ : a) (α : a.root) (hpos : 0 < α.1 H₀)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) (hH : φ sl2H ∈ a) (hαH : α.1 ⟨φ sl2H, hH⟩ = 2)
    (hE : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (j : U →ₗ[ℝ] L) (hj : Function.Injective j)
    (hB : j.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule)) :
    let C := ((LinearMap.ker (α.1 : a →ₗ[ℝ] ℝ)).map a.incl.toLinearMap).comap j
    let S := (⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule).comap j
    ∃ YH YE : U, j YH = φ sl2H ∧ j YE = φ sl2E ∧
      ∀ Y : U, ∃ (c d : ℝ) (Z W : U), Z ∈ C ∧ W ∈ S ∧
        Y = c • YH + d • YE + Z + W := by
  classical
  intro C S
  let N : Submodule ℝ L :=
    ⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let S₀ : Submodule ℝ L :=
    ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  have haB : a.toSubmodule ≤ j.range := by rw [hB]; exact le_sup_left
  have hNB : N ≤ j.range := by rw [hB]; exact le_sup_right
  have hSN : S₀ ≤ N := iSup_le fun β ↦ le_iSup_of_le
    (⟨β.1, β.property.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl
  have hEroot : φ sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace _ _ hE
  have hEN : φ sl2E ∈ N :=
    (le_iSup_of_le (⟨α, hpos⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl :
      (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ N) hEroot
  obtain ⟨YH, hYH⟩ := haB hH
  obtain ⟨YE, hYE⟩ := hNB hEN
  let E₀ : Submodule ℝ L := Submodule.span ℝ ({φ sl2E} : Set L)
  have hαspan : (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ E₀ := by
    intro X hX
    have hdim := (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical a
      (α.1 : a → ℝ) (a.isNonZero_coe_root α) α.1.genWeightSpace_ne_bot).1
    let e : rootSpace a (α.1 : a → ℝ) := ⟨φ sl2E, hEroot⟩
    have he : e ≠ 0 := by
      intro hz
      exact sl2Hom_upper_ne_zero_of_ne_zero φ hφ (congrArg Subtype.val hz)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e he).mp hdim ⟨X, hX⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  have hNparts : N ≤ E₀ ⊔ S₀ := by
    refine iSup_le fun β ↦ ?_
    by_cases hb : β.1 = α
    · have hroot : (rootSpace a (β.1.1 : a → ℝ)).toSubmodule =
          (rootSpace a (α.1 : a → ℝ)).toSubmodule := by rw [hb]
      rw [hroot]
      exact hαspan.trans le_sup_left
    · have hroot : (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ S₀ :=
        le_iSup_of_le
          (⟨β.1, β.property, hb⟩ : {γ : a.root // 0 < γ.1 H₀ ∧ γ ≠ α}) le_rfl
      exact hroot.trans le_sup_right
  refine ⟨YH, YE, hYH, hYE, fun Y ↦ ?_⟩
  have hY : j Y ∈ a.toSubmodule ⊔ N := hB ▸ LinearMap.mem_range_self j Y
  obtain ⟨X, hX, P, hP, hYP⟩ := Submodule.mem_sup.mp hY
  obtain ⟨D, hD, P₀, hP₀, hDP⟩ := Submodule.mem_sup.mp (hNparts hP)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hD
  let Xₐ : a := ⟨X, hX⟩
  let Hₐ : a := ⟨φ sl2H, hH⟩
  let c : ℝ := α.1 Xₐ / 2
  let X₀ : a := Xₐ - c • Hₐ
  have hX₀ : α.1 X₀ = 0 := by
    change (α.1 : a →ₗ[ℝ] ℝ) (Xₐ - (α.1 Xₐ / 2) • Hₐ) = 0
    rw [map_sub, map_smul, show (α.1 : a →ₗ[ℝ] ℝ) Hₐ = 2 from hαH, smul_eq_mul]
    change α.1 Xₐ - (α.1 Xₐ / 2) * 2 = 0
    ring
  obtain ⟨Z, hZ⟩ := haB X₀.property
  obtain ⟨W, hW⟩ := hNB (hSN hP₀)
  change j Z = (X₀ : L) at hZ
  change j W = P₀ at hW
  refine ⟨c, d, Z, W, ?_, ?_, ?_⟩
  · exact ⟨X₀, hX₀, hZ.symm⟩
  · change j W ∈ S₀
    rw [hW]
    exact hP₀
  · apply hj
    rw [map_add, map_add, map_add, map_smul, map_smul, hYH, hYE, hZ, hW,
      ← hYP, ← hDP, ← hd]
    change X + (d • φ sl2E + P₀) =
      c • φ sl2H + d • φ sl2E + (X - c • φ sl2H) + P₀
    abel

end Langlands.RealCoveringGroups
