import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductIrreducibility

/-! # Irreducibility for the compact and infinitesimal actions on a finite product -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

section TensorDifferential

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid L] [Module ℂ L]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)]

/-- The sum of the infinitesimal operators acting separately on the tensor factors.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def piTensorProductDifferential (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (M i)) :
    L →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, M i) :=
  ∑ i, ((PiTensorProduct.mapMultilinear ℂ M M).toLinearMap (fun _ ↦ LinearMap.id) i).comp
    (d i)

/-- Each summand of the differential changes one argument of a pure tensor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem piTensorProductDifferential_tprod (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (M i))
    (Z : L) (m : ∀ i, M i) :
    piTensorProductDifferential d Z (PiTensorProduct.tprod ℂ m) =
      ∑ i, PiTensorProduct.tprod ℂ (Function.update m i (d i Z (m i))) := by
  unfold piTensorProductDifferential
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  change PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (d i Z))
      (PiTensorProduct.tprod ℂ m) = _
  rw [PiTensorProduct.map_tprod]
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext j
  exact Function.apply_update (fun j A ↦ A (m j)) (fun _ ↦ LinearMap.id) i (d i Z) j

end TensorDifferential

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem piTensorProductDifferential_eq_factor
    {ι g : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup g] [Module ℂ g]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (d : ∀ i, g →ₗ[ℂ] Module.End ℂ (V i)) (X : g) (i : ι)
    (h : ∀ j, j ≠ i → d j X = 0) :
    piTensorProductDifferential d X = piTensorFactorAlgHom i (d i X) := by
  unfold piTensorProductDifferential
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rfl
  · intro j _ hj
    rw [h j hj, map_zero]

set_option maxHeartbeats 1100000 in
/-- A finite tensor of simple joint modules with multiplicity-one compact
types is simple for the product compact action and the sum of the factor
Lie actions, when all tuples of infinitesimal directions are attained.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isSimpleModule_externalPiTensorProduct
    {ι g : Type*} [Fintype ι] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
    {K L M U : ι → Type*} [∀ i, Group (K i)]
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℂ (L i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i, Representation ℂ (K i) (M i))
    (d : ∀ i, L i →ₗ⁅ℂ⁆ Module.End ℂ (M i))
    [∀ i, IsSimpleModule (jointActionAlgebra (ρ i) (d i)) (M i)]
    (μ : ∀ i, Representation ℂ (K i) (U i)) (f : ∀ i, (μ i).IntertwiningMap (ρ i))
    (hf : ∀ i, f i ≠ 0) (hm : ∀ i, Module.finrank ℂ ((μ i).IntertwiningMap (ρ i)) = 1)
    (p : ∀ i, g →ₗ[ℂ] L i) (hp : Function.Surjective (fun X i ↦ p i X))
    (D : g →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, M i))
    (hD : D.toLinearMap = piTensorProductDifferential (fun i ↦ (d i).toLinearMap.comp (p i))) :
    IsSimpleModule (jointActionAlgebra (externalPiTensorProduct ρ) D) (⨂[ℂ] i, M i) := by
  let A (i : ι) := jointActionAlgebra (ρ i) (d i)
  let b (i : ι) := Module.Free.chooseBasis ℂ (M i)
  let j (i : ι) : Module.Free.ChooseBasisIndex ℂ (M i) := by
    letI : Nontrivial (M i) := IsSimpleModule.nontrivial (A i) (M i)
    letI : Nonempty (Module.Free.ChooseBasisIndex ℂ (M i)) := (b i).index_nonempty
    exact Classical.arbitrary _
  have hj : Basis.piTensorProduct b j ≠ 0 := (Basis.piTensorProduct b).ne_zero j
  let : Nontrivial (⨂[ℂ] i, M i) := ⟨⟨_, 0, hj⟩⟩
  apply (isSimpleModule_jointActionModule_iff (externalPiTensorProduct ρ) D).mpr
  intro S hK hL
  rw [algebraActionRepresentation_jointActionCompactHom] at hK
  have hEnd (i : ι) (a : Module.End (A i) (M i)) : ∃ c : ℂ, ∀ v, a v = c • v := by
    let k := jointActionCompactHom (ρ i) (d i)
    have he := algebraActionRepresentation_jointActionCompactHom (ρ i) (d i)
    let f₀ : (μ i).IntertwiningMap (algebraActionRepresentation k (M i)) :=
      ⟨(f i).toLinearMap, fun u ↦ by
        rw [show algebraActionRepresentation k (M i) = ρ i from he]
        exact (f i).isIntertwining' u⟩
    have hf₀ : f₀ ≠ 0 := fun h ↦ hf i (DFunLike.ext _ _ fun u ↦ DFunLike.congr_fun h u)
    have hm₀ : Module.finrank ℂ ((μ i).IntertwiningMap (algebraActionRepresentation k (M i))) =
        1 := by
      rw [show algebraActionRepresentation k (M i) = ρ i from he]
      exact hm i
    exact endomorphism_isScalar_of_multiplicity_one (μ i) k f₀ hf₀ hm₀ a
  refine eq_bot_or_eq_top_of_piTensorProduct_invariant (A := fun i ↦ ↥(A i)) hEnd S ?_
  intro i a x hx
  change piTensorFactorAlgHom i (a : Module.End ℂ (M i)) x ∈ S
  rcases a with ⟨a, ha⟩
  change a ∈ Algebra.adjoin ℂ (Set.range (ρ i) ∪ Set.range (d i)) at ha
  change piTensorFactorAlgHom i a x ∈ S
  revert x
  refine Algebra.adjoin_induction (p := fun b _ ↦ ∀ x ∈ S, piTensorFactorAlgHom i b x ∈ S)
    ?_ ?_ ?_ ?_ ha
  · rintro _ (⟨k, rfl⟩ | ⟨Y, rfl⟩) x hx
    · have he :
          (fun j ↦ ρ j (Pi.mulSingle i k j)) = Pi.mulSingle i (ρ i k) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [Pi.mulSingle_eq_same]
        · rw [Pi.mulSingle_eq_of_ne hji, Pi.mulSingle_eq_of_ne hji, map_one]
      have hk := hK (Pi.mulSingle i k) x hx
      change PiTensorProduct.map (fun j ↦ ρ j (Pi.mulSingle i k j)) x ∈ S at hk
      simpa only [he, piTensorFactorAlgHom_apply] using hk
    · obtain ⟨X, hX⟩ := hp (Pi.single i Y)
      have hXi : p i X = Y := (congrFun hX i).trans (Pi.single_eq_same i Y)
      have hne (j : ι) (hji : j ≠ i) :
          ((d j).toLinearMap.comp (p j)) X = 0 := by
        have h : p j X = 0 := (congrFun hX j).trans (Pi.single_eq_of_ne hji Y)
        change d j (p j X) = 0
        rw [h, map_zero]
      have hDX : D X = piTensorFactorAlgHom i (d i Y) := by
        change D.toLinearMap X = _
        rw [hD, piTensorProductDifferential_eq_factor _ _ i hne]
        exact congrArg (piTensorFactorAlgHom i) (congrArg (d i) hXi)
      have h := hL X x hx
      change D X x ∈ S at h
      rwa [hDX] at h
  · intro c x hx
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem c hx
  · intro a b _ _ ha hb x hx
    simpa only [map_add, LinearMap.add_apply] using S.add_mem (ha x hx) (hb x hx)
  · intro a b _ _ ha hb x hx
    simpa only [map_mul, Module.End.mul_apply] using ha _ (hb x hx)

end Langlands.RealCoveringGroups
