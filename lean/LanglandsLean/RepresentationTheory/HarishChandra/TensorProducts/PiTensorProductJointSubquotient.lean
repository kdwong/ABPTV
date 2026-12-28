import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductJointAction
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductDistinguishedSubquotient
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-! # Distinguished subquotients of a finite product -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Tensoring intertwiners for the factor infinitesimal operators
intertwines their sums on the two tensor products.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem piTensorProductDifferential_intertwines
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid L] [Module ℂ L]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module ℂ (N i)]
    (d : ∀ i, L →ₗ[ℂ] Module.End ℂ (M i)) (e : ∀ i, L →ₗ[ℂ] Module.End ℂ (N i))
    (f : ∀ i, M i →ₗ[ℂ] N i) (h : ∀ i X m, f i (d i X m) = e i X (f i m)) (X : L) :
    (PiTensorProduct.map f).comp (piTensorProductDifferential d X) =
      (piTensorProductDifferential e X).comp (PiTensorProduct.map f) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro m
  change PiTensorProduct.map f (piTensorProductDifferential d X (PiTensorProduct.tprod ℂ m)) =
    piTensorProductDifferential e X (PiTensorProduct.map f (PiTensorProduct.tprod ℂ m))
  rw [piTensorProductDifferential_tprod, map_sum, PiTensorProduct.map_tprod,
    piTensorProductDifferential_tprod]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiTensorProduct.map_tprod]
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext j
  exact (Function.apply_update (fun j (v : M j) ↦ f j v) m i (d i X (m i)) j).trans
    (congrArg (fun v ↦ Function.update (fun j ↦ f j (m j)) i v j) (h i X (m i)))

section LinearMaps

variable {ι : Type*} [Fintype ι] {M N : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℂ (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]

private theorem piTensor_map_injective (f : ∀ i, M i →ₗ[ℂ] N i)
    (hf : ∀ i, Function.Injective (f i)) : Function.Injective (PiTensorProduct.map f) := by
  let g (i : ι) := (f i).leftInverse
  have h (i : ι) : (g i).comp (f i) = LinearMap.id :=
    LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr (hf i))
  refine Function.LeftInverse.injective (show Function.LeftInverse (PiTensorProduct.map g)
    (PiTensorProduct.map f) from fun x ↦ ?_)
  change (PiTensorProduct.map g ∘ₗ PiTensorProduct.map f) x = x
  simp only [← PiTensorProduct.map_comp, h, PiTensorProduct.map_id, LinearMap.id_apply]

omit [Fintype ι] in
private theorem piTensor_map_surjective (f : ∀ i, M i →ₗ[ℂ] N i)
    (hf : ∀ i, Function.Surjective (f i)) : Function.Surjective (PiTensorProduct.map f) := by
  intro y
  induction y using PiTensorProduct.induction_on with
  | add u v hu hv =>
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨v', rfl⟩ := hv
    exact ⟨u' + v', map_add _ _ _⟩
  | smul_tprod z m =>
    choose n hn using fun i ↦ hf i (m i)
    refine ⟨z • PiTensorProduct.tprod ℂ n, ?_⟩
    simp only [map_smul, PiTensorProduct.map_tprod, hn]

/-- A pure tensor with all factors nonzero is nonzero. -/
theorem piTensor_tprod_ne_zero (v : ∀ i, N i) (hv : ∀ i, v i ≠ 0) :
    PiTensorProduct.tprod ℂ v ≠ 0 := by
  choose f hf using fun i ↦ Module.Projective.exists_dual_eq_one ℂ (hv i)
  intro h
  have ht := congrArg (fun x ↦ PiTensorProduct.dualDistrib
    (PiTensorProduct.tprod ℂ f) x) h
  simpa only [PiTensorProduct.dualDistrib_apply, hf, Finset.prod_const_one, map_zero, one_ne_zero] using ht

end LinearMaps

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A joint embedding of the tensor of finitely many ambient modules
realizes the tensor of their simple subquotients inside its target.
The subquotient contains the tensor of the specified compact types.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_jointAction_simpleSubquotient_of_externalPiTensorProduct_embedding
    {ι g E : Type*} [Fintype ι] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup E] [Module ℂ E]
    {K L V S Q U : ι → Type*} [∀ i, Group (K i)]
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℂ (L i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module ℂ (Q i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i, Representation ℂ (K i) (V i))
    (η : ∀ i, Representation ℂ (K i) (S i))
    (π : ∀ i, Representation ℂ (K i) (Q i))
    (b : ∀ i, L i →ₗ⁅ℂ⁆ Module.End ℂ (V i))
    (c : ∀ i, L i →ₗ⁅ℂ⁆ Module.End ℂ (S i))
    (a : ∀ i, L i →ₗ⁅ℂ⁆ Module.End ℂ (Q i))
    [∀ i, IsSimpleModule (jointActionAlgebra (π i) (a i)) (Q i)]
    (j : ∀ i, (η i).IntertwiningMap (ρ i)) (q : ∀ i, (η i).IntertwiningMap (π i))
    (hj : ∀ i, Function.Injective (j i)) (hq : ∀ i, Function.Surjective (q i))
    (hjL : ∀ i X v, j i (c i X v) = b i X (j i v))
    (hqL : ∀ i X v, q i (c i X v) = a i X (q i v))
    (μ : ∀ i, Representation ℂ (K i) (U i)) (f : ∀ i, (μ i).IntertwiningMap (π i))
    (hf : ∀ i, f i ≠ 0) (hm : ∀ i, Module.finrank ℂ ((μ i).IntertwiningMap (π i)) = 1)
    (p : ∀ i, g →ₗ[ℂ] L i) (hp : Function.Surjective (fun X i ↦ p i X))
    (ζ : Representation ℂ (∀ i, K i) E) (D : g →ₗ⁅ℂ⁆ Module.End ℂ E)
    (T : (externalPiTensorProduct ρ).IntertwiningMap ζ) (hT : Function.Injective T)
    (hTL : ∀ X v, T (piTensorProductDifferential (fun i ↦ (b i).toLinearMap.comp (p i)) X v) =
      D X (T v)) :
    ∃ d : g →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, Q i),
      d.toLinearMap = piTensorProductDifferential (fun i ↦ (a i).toLinearMap.comp (p i)) ∧
      IsSimpleJointTypeSubquotient ζ D (externalPiTensorProduct μ) (externalPiTensorProduct π) d := by
  let J := T.comp (externalPiTensorProductMap j)
  let R := externalPiTensorProductMap q
  have hJ : Function.Injective J := hT.comp (piTensor_map_injective (fun i ↦ (j i).toLinearMap) hj)
  have hR : Function.Surjective R := piTensor_map_surjective (fun i ↦ (q i).toLinearMap) hq
  let C := piTensorProductDifferential (fun i ↦ (c i).toLinearMap.comp (p i))
  let A := piTensorProductDifferential (fun i ↦ (a i).toLinearMap.comp (p i))
  have hCJ (X : g) (v : ⨂[ℂ] i, S i) : J (C X v) = D X (J v) := by
    have h := piTensorProductDifferential_intertwines (fun i ↦ (c i).toLinearMap.comp (p i))
      (fun i ↦ (b i).toLinearMap.comp (p i)) (fun i ↦ (j i).toLinearMap)
      (fun i Y w ↦ hjL i (p i Y) w) X
    exact (congrArg T (DFunLike.congr_fun h v)).trans (hTL X (externalPiTensorProductMap j v))
  have hCR (X : g) (v : ⨂[ℂ] i, S i) : R (C X v) = A X (R v) :=
    DFunLike.congr_fun (piTensorProductDifferential_intertwines (fun i ↦ (c i).toLinearMap.comp (p i))
      (fun i ↦ (a i).toLinearMap.comp (p i)) (fun i ↦ (q i).toLinearMap)
      (fun i Y w ↦ hqL i (p i Y) w) X) v
  let C' : g →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, S i) :=
    ⟨C, fun {X Y} ↦ by
      apply LinearMap.ext
      intro v
      apply hJ
      change J (C ⁅X, Y⁆ v) = J (⁅C X, C Y⁆ v)
      rw [hCJ]
      have h := congrArg (fun F : Module.End ℂ E ↦ F (J v)) (D.map_lie X Y)
      refine h.trans ?_
      simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hCJ]⟩
  let A' : g →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] i, Q i) :=
    ⟨A, fun {X Y} ↦ by
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := hR v
      change A ⁅X, Y⁆ (R w) = ⁅A X, A Y⁆ (R w)
      rw [← hCR]
      have h := congrArg (fun F : Module.End ℂ (⨂[ℂ] i, S i) ↦ R (F w)) (C'.map_lie X Y)
      refine h.trans ?_
      change R (⁅C X, C Y⁆ w) = _
      simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hCR]⟩
  have hs := isSimpleModule_externalPiTensorProduct π a μ f hf hm p hp A' rfl
  obtain ⟨P, N, e, he, heL⟩ := exists_jointAction_simpleSubquotient_of_intertwiners
    ζ D (externalPiTensorProduct η) C' (externalPiTensorProduct π) A' hs J hJ hCJ R hR hCR
  refine ⟨A', rfl, P, N, e, he, heL, e.symm.toIntertwiningMap.comp (externalPiTensorProductMap f), ?_⟩
  have hu₀ (i : ι) : ∃ u, f i u ≠ 0 := by
    by_contra! h
    exact hf i (DFunLike.ext _ _ h)
  choose u hu using hu₀
  intro hzero
  have h := DFunLike.congr_fun hzero (PiTensorProduct.tprod ℂ u)
  change e.symm (PiTensorProduct.map (fun i ↦ (f i).toLinearMap) (PiTensorProduct.tprod ℂ u)) = 0 at h
  rw [PiTensorProduct.map_tprod] at h
  exact piTensor_tprod_ne_zero (fun i ↦ f i (u i)) hu
    (e.symm.injective (h.trans e.symm.toLinearEquiv.map_zero.symm))

end Langlands.RealCoveringGroups
