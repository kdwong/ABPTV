import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPiProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalPiTensorDecomposition
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Smooth finite representations on the compact Levi product -/

noncomputable section

open scoped ContDiff Manifold TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

local instance compactPiModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactPiScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The external tensor of finitely many smooth finite-dimensional
compact types is smooth for the actual product with smooth projections.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isSmoothFiniteRepresentation_externalPiTensorProduct
    {ι E H : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' K V : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, ChartedSpace (H' i) (K i)]
    [ChartedSpace H (∀ i, K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (hproj : ∀ i, ContMDiff I (I' i) ∞ (fun k : (∀ j, K j) ↦ k i))
    (ρ : ∀ i, Representation ℂ (K i) (V i))
    (hρ : ∀ i, IsSmoothFiniteRepresentation (I := I' i) inferInstance (ρ i)) :
    IsSmoothFiniteRepresentation (I := I) inferInstance (externalPiTensorProduct ρ) := by
  classical
  let b (i : ι) := Module.finBasis ℂ (V i)
  let B := Basis.piTensorProduct b
  let J := (i : ι) → Fin (Module.finrank ℂ (V i))
  let : Fintype J := Fintype.ofFinite ((i : ι) → Fin (Module.finrank ℂ (V i)))
  let e : (⨂[ℂ] i, V i) ≃ₗ[ℂ] (J → ℂ) := B.equivFun
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  refine (isSmoothFiniteRepresentation_iff_contMDiff (F := J → ℂ) inferInstance
    (externalPiTensorProduct ρ) e).mpr ?_
  intro y
  induction y using PiTensorProduct.induction_on with
  | add y z hy hz =>
    have h : (fun k ↦ e (externalPiTensorProduct ρ k (y + z))) =
        (fun k ↦ e (externalPiTensorProduct ρ k y)) + (fun k ↦ e (externalPiTensorProduct ρ k z)) := by
      funext k
      simp only [map_add, Pi.add_apply]
    rw [h]
    exact hy.add hz
  | smul_tprod c v =>
    apply contMDiff_pi_space.mpr
    intro a
    let F (i : ι) (k : ∀ j, K j) := (b i).coord (a i) (ρ i (k i) (v i))
    have hF (i : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (F i) :=
      (contMDiff_linearMap_finite_orbit inferInstance (ρ i) (hρ i) ((b i).coord (a i))
        (v i)).comp (hproj i)
    have hf : (fun k ↦ e (externalPiTensorProduct ρ k
        (c • PiTensorProduct.tprod ℂ v)) a) = fun k ↦ c * ∏ i, F i k := by
      funext k
      change (B.repr (externalPiTensorProduct ρ k (c • PiTensorProduct.tprod ℂ v))) a = _
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      change c * (B.repr (PiTensorProduct.map (fun i ↦ ρ i (k i)) (PiTensorProduct.tprod ℂ v))) a = _
      rw [PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
      rfl
    rw [hf]
    exact contMDiff_const.mul (contMDiff_finsetProd (t := Finset.univ) (fun i _ ↦ hF i))

end Langlands.RealCoveringGroups
