import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalCasimirAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected

/-! # The trace Casimir on the original orthogonal-finite inducing space -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₛ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "E" => (LieGroups.unitsLieAlgebraEquiv (A := M))
local notation "s" => ((H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "ιₛ" => ((K).subtype.comp (s))

attribute [local instance] typeACasimirRealEndomorphismAlgebra typeACasimirInducedAddCommGroup

set_option backward.isDefEq.respectTransparency false in
/-- In the triangular–orthogonal factorization the orthogonal factor
may be taken to have determinant one by adjusting the triangular factor.

Blueprint: unitary_shimura.type_a_casimir_induction
-/
theorem exists_typeATriangularSpecialOrthogonalFactors (j : J) (g : GL) :
    ∃ b : B, ∃ k : SO, (b : GL) * (ιₛ) k = g := by
  obtain ⟨b, q, _, _, h⟩ := exists_typeATriangularOrthogonalFactors (J := J)
  obtain ⟨hb, hq, hmul⟩ := h g
  let k : K := ⟨q g, hq⟩
  let e := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  have he (u : H) : (ιₛ) (e.symm u) = ((u : K) : GL) :=
    congrArg (fun v : H ↦ ((v : K) : GL)) (e.apply_symm_apply u)
  rcases typeAOrthogonal_mem_kernel_or_translate j k with hk | hk
  · refine ⟨⟨b g, hb⟩, e.symm ⟨k, hk⟩, ?_⟩
    rw [he]
    exact hmul
  · let r := typeAOrthogonalReflection j
    have hr : (r : GL) ∈ B := by
      intro u v huv
      change v < u at huv
      change Matrix.diagonal _ u v = 0
      simp [huv.ne']
    let q₀ : H := ⟨r⁻¹ * k, hk⟩
    refine ⟨⟨b g * (r : GL), (B).mul_mem hb hr⟩, e.symm q₀, ?_⟩
    rw [he]
    change b g * (r : GL) * ((r : GL)⁻¹ * q g) = g
    rw [mul_assoc, mul_inv_cancel_left]
    exact hmul

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The trace Casimir has the computed scalar on the actual orthogonal-finite
normalized principal series for the real general linear group.

Blueprint: unitary_shimura.type_a_casimir_induction
-/
theorem typeASphericalCasimir_scalar_orthogonal (j : J) (lam : J → ℝ) :
    let ν := typeAMatrixParameter lam
    let roots := typeAMatrixPositiveRoots J
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let P := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    ∀ f : P.toSubmodule,
      UniversalEnvelopingAlgebra.lift ℝ (typeASphericalMatrixLieAction (K).subtype ν roots)
        (typeAMatrixCasimir J) f =
          (↑(∑ i, (lam i ^ 2 - typeAPositiveRootHalfSum i ^ 2)) : ℂ) • f := by
  intro ν roots σ P f
  let Q := smoothFiniteCoinducedSubrepresentation Iₘ (ιₛ) (B).subtype σ
  have hι : ContMDiff Iₛ Iₘ ∞ (ιₛ) := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialOrthogonalCayley_coe
  let : ConnectedSpace SO := (pathConnectedSpace_standardSpecialOrthogonal (J := J)).connectedSpace
  let T : P.toSubmodule →ₗ[ℂ] Q.toSubmodule :=
    { toFun := fun u ↦ ⟨u.val, u.property.1, by
        obtain ⟨S, hS, hfin⟩ := u.property.2
        exact ⟨{ toSubmodule := S.toSubmodule
                 apply_mem_toSubmodule := fun k ↦ S.apply_mem_toSubmodule ((s) k) }, hS, hfin⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT : Function.Injective T := by
    intro u v h
    exact Subtype.ext (congrArg (fun w : Q.toSubmodule ↦ w.val) h)
  let d₀ := typeASphericalMatrixLieAction (K).subtype ν roots
  let d₁ := typeASphericalMatrixLieAction (ιₛ) ν roots
  have hD (X : M) (u : P.toSubmodule) : T (d₀ X u) = d₁ X (T u) := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (differentiatedInducedAction (I := Iₘ) (K).subtype (B).subtype σ
        ((1 : ℂ) ⊗ₜ[ℝ] (E).symm X) u).val.val g =
      (differentiatedInducedAction (I := Iₘ) (ιₛ) (B).subtype σ
        ((1 : ℂ) ⊗ₜ[ℝ] (E).symm X) (T u)).val.val g
    rw [differentiatedInducedAction_tmul_apply, differentiatedInducedAction_tmul_apply]
    rfl
  have hΩ : T (UniversalEnvelopingAlgebra.lift ℝ d₀ (typeAMatrixCasimir J) f) =
      UniversalEnvelopingAlgebra.lift ℝ d₁ (typeAMatrixCasimir J) (T f) := by
    simp only [typeAMatrixCasimir, map_sum, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
      LinearMap.sum_apply, Module.End.mul_apply, hD]
  apply hT
  rw [hΩ, map_smul]
  exact typeASphericalCasimir_scalar_of_connected Iₛ (ιₛ) hι
    (exists_typeATriangularSpecialOrthogonalFactors j) lam (T f)

end Langlands.RealCoveringGroups
