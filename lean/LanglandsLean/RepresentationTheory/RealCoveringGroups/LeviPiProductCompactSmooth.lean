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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The tensor of the Cartan equivalences allows the two product
representations to use common coefficient coordinates, with equal
restrictions to the product Cartan and with smooth orbit maps.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_smoothPiTensorProducts_with_common_cartan
    {ι EB FB EK FK W : Type*} [Fintype ι]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace FB]
    (IB : ModelWithCorners ℝ EB FB)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace FK]
    (IK : ModelWithCorners ℝ EK FK)
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {Eᵦ Fᵦ Eₖ Fₖ B K M V U : ι → Type*}
    [∀ i, NormedAddCommGroup (Eᵦ i)] [∀ i, NormedSpace ℝ (Eᵦ i)]
    [∀ i, TopologicalSpace (Fᵦ i)] (Iᵦ : ∀ i, ModelWithCorners ℝ (Eᵦ i) (Fᵦ i))
    [∀ i, NormedAddCommGroup (Eₖ i)] [∀ i, NormedSpace ℝ (Eₖ i)]
    [∀ i, TopologicalSpace (Fₖ i)] (Iₖ : ∀ i, ModelWithCorners ℝ (Eₖ i) (Fₖ i))
    [∀ i, Group (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, ChartedSpace (Fᵦ i) (B i)]
    [∀ i, Group (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, ChartedSpace (Fₖ i) (K i)]
    [∀ i, Group (M i)] [ChartedSpace FB (∀ i, B i)] [ChartedSpace FK (∀ i, K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, Module.Finite ℂ (U i)]
    (j : ∀ i, M i →* B i) (u : ∀ i, M i →* K i)
    (hB : ∀ i, ContMDiff IB (Iᵦ i) ∞ (Pi.evalMonoidHom B i))
    (hK : ∀ i, ContMDiff IK (Iₖ i) ∞ (Pi.evalMonoidHom K i))
    (σ : ∀ i, Representation ℂ (B i) (V i))
    (μ : ∀ i, Representation ℂ (K i) (U i))
    (hσ : ∀ i, IsSmoothFiniteRepresentation (I := Iᵦ i) inferInstance (σ i))
    (hμ : ∀ i, IsSmoothFiniteRepresentation (I := Iₖ i) inferInstance (μ i))
    (c : ∀ i, Representation.Equiv ((μ i).comp (u i)) ((σ i).comp (j i)))
    (T : (⨂[ℂ] i, V i) ≃ₗ[ℂ] W) :
    ∃ (σₚ : Representation ℂ (∀ i, B i) W) (μₚ : Representation ℂ (∀ i, K i) W)
      (a : Representation.Equiv (externalPiTensorProduct σ) σₚ)
      (b : Representation.Equiv (externalPiTensorProduct μ) μₚ),
      a.toLinearEquiv = T ∧
      b.toLinearEquiv = (externalPiTensorProductCongr c).toLinearEquiv.trans T ∧
      σₚ.comp (MonoidHom.piMap j) = μₚ.comp (MonoidHom.piMap u) ∧
      IsSmoothFiniteRepresentation (I := IB) inferInstance σₚ ∧
      IsSmoothFiniteRepresentation (I := IK) inferInstance μₚ := by
  let e := externalPiTensorProductCongr c
  let Q := e.toLinearEquiv.trans T
  let σₚ : Representation ℂ (∀ i, B i) W := (T.conjAlgEquiv ℂ).toMonoidHom.comp
    (externalPiTensorProduct σ)
  let μₚ : Representation ℂ (∀ i, K i) W := (Q.conjAlgEquiv ℂ).toMonoidHom.comp
    (externalPiTensorProduct μ)
  let a : Representation.Equiv (externalPiTensorProduct σ) σₚ :=
    Representation.Equiv.mk T (fun x ↦ LinearMap.ext fun w ↦ by
      change T (externalPiTensorProduct σ x w) = T (externalPiTensorProduct σ x (T.symm (T w)))
      rw [T.symm_apply_apply])
  let b : Representation.Equiv (externalPiTensorProduct μ) μₚ :=
    Representation.Equiv.mk Q (fun x ↦ LinearMap.ext fun w ↦ by
      change Q (externalPiTensorProduct μ x w) = Q (externalPiTensorProduct μ x (Q.symm (Q w)))
      rw [Q.symm_apply_apply])
  have hC : σₚ.comp (MonoidHom.piMap j) = μₚ.comp (MonoidHom.piMap u) := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro w
    let σC := externalPiTensorProduct (fun i ↦ (σ i).comp (j i))
    let μC := externalPiTensorProduct (fun i ↦ (μ i).comp (u i))
    change T (σC x (T.symm w)) = T (e (μC x (e.symm (T.symm w))))
    have he : e (μC x (e.symm (T.symm w))) = σC x (e (e.symm (T.symm w))) :=
      e.toIntertwiningMap.isIntertwining μC σC x (e.symm (T.symm w))
    rw [he, e.apply_symm_apply]
  exact ⟨σₚ, μₚ, a, b, rfl, rfl, hC,
    isSmoothFiniteRepresentation_of_representationEquiv
      (isSmoothFiniteRepresentation_externalPiTensorProduct IB Iᵦ hB σ hσ) a,
    isSmoothFiniteRepresentation_of_representationEquiv
      (isSmoothFiniteRepresentation_externalPiTensorProduct IK Iₖ hK μ hμ) b⟩

end Langlands.RealCoveringGroups
