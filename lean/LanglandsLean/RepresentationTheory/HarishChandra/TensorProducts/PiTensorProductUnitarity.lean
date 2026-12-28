import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductJointSubquotient
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Unitarizability of finite external tensor products -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1000000 in
/-- The tensor of a finite family of positive inner products is positive
and has the expected product of factor values on pure tensors.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_piTensorProductInnerProductCore
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (c : ∀ i, InnerProductSpace.Core ℂ (V i)) :
    ∃ C : InnerProductSpace.Core ℂ (⨂[ℂ] i, V i),
      ∀ v w : ∀ i, V i,
        C.inner (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
          ∏ i, (c i).inner (v i) (w i) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card ι = n := ⟨_, rfl⟩
  induction n generalizing ι with
  | zero =>
    let : IsEmpty ι := (Nat.card_eq_zero.1 hn).resolve_right <| Finite.not_infinite inferInstance
    let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := V) ι
    let C : InnerProductSpace.Core ℂ ℂ := InnerProductSpace.toCore
    refine ⟨pullbackInnerProduct C e.toLinearMap e.injective, fun v w ↦ ?_⟩
    change inner ℂ (e (PiTensorProduct.tprod ℂ v)) (e (PiTensorProduct.tprod ℂ w)) = _
    rw [PiTensorProduct.isEmptyEquiv_apply_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]
    simp
  | succ n ih =>
    let : Nonempty ι := ((Nat.card_pos_iff (α := ι)).1 (by omega)).1
    let i : ι := Classical.arbitrary ι
    let J := ↑(({i}ᶜ : Set ι))
    let : Fintype J := Fintype.ofFinite J
    have hJ : Nat.card J = n := Set.ncard_compl_of_ncard_eq_add _
      (by simpa [Nat.card_eq_fintype_card] using hn)
    obtain ⟨D, hD⟩ := ih (fun j : J ↦ c j) hJ
    let U := ⨂[ℂ] j : J, V j
    let e := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
    let : NormedAddCommGroup U := D.toNormedAddCommGroup
    let : NormedAddCommGroup (V i) := (c i).toNormedAddCommGroup
    let : InnerProductSpace ℂ U := InnerProductSpace.ofCore D.toCore
    let : InnerProductSpace ℂ (V i) := InnerProductSpace.ofCore (c i).toCore
    let F : InnerProductSpace.Core ℂ (U ⊗[ℂ] V i) := InnerProductSpace.toCore
    refine ⟨pullbackInnerProduct F e.toLinearMap e.injective, fun v w ↦ ?_⟩
    change inner ℂ (e (PiTensorProduct.tprod ℂ v)) (e (PiTensorProduct.tprod ℂ w)) = _
    rw [PiTensorProduct.equivPiTensorComplSingletonTensor_tprod,
      PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, TensorProduct.inner_tmul]
    change D.inner (PiTensorProduct.tprod ℂ (fun j : J ↦ v j))
        (PiTensorProduct.tprod ℂ (fun j : J ↦ w j)) * (c i).inner (v i) (w i) = _
    rw [hD, ← Finset.prod_subtype (Finset.univ.erase i) (fun j ↦ by simp [J])
      (fun j ↦ (c j).inner (v j) (w j)), Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

attribute [local instance 100] LieRing.ofAssociativeRing

section Invariance

variable {ι g : Type*} [Fintype ι] [DecidableEq ι] {K L V : ι → Type*}
  [∀ i, Group (K i)] [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)]
  [LieRing g] [LieAlgebra ℝ g]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, Module ℝ (V i)] [∀ i, IsScalarTower ℝ ℂ (V i)]

omit [Fintype ι] [∀ i, Module ℝ (V i)] [∀ i, IsScalarTower ℝ ℂ (V i)] in
private theorem piTensorFactorAlgHom_tprod (i : ι) (A : Module.End ℂ (V i))
    (v : ∀ j, V j) :
    piTensorFactorAlgHom i A (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v i (A (v i))) := by
  rw [piTensorFactorAlgHom_apply, PiTensorProduct.map_tprod]
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext j
  exact Function.apply_update (fun j (B : Module.End ℂ (V j)) ↦ B (v j)) 1 i A j

omit [Fintype ι] [∀ i, Module ℝ (V i)] [∀ i, IsScalarTower ℝ ℂ (V i)] in
private theorem externalPiTensorProduct_mulSingle (ρ : ∀ i, Representation ℂ (K i) (V i))
    (i : ι) (k : K i) :
    externalPiTensorProduct ρ (Pi.mulSingle i k) = piTensorFactorAlgHom i (ρ i k) := by
  rw [piTensorFactorAlgHom_apply]
  change PiTensorProduct.map (fun j ↦ ρ j (Pi.mulSingle i k j)) = _
  apply congrArg PiTensorProduct.map
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hji, Pi.mulSingle_eq_of_ne hji, map_one]

set_option maxHeartbeats 1200000 in
/-- The finite external tensor product of nonzero factors is unitarizable
exactly when every factor is, for the product compact action and the sum
of the infinitesimal actions through jointly surjective projections.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizable_externalPiTensorProduct_iff
    [∀ i, Nontrivial (V i)]
    (ρ : ∀ i, Representation ℂ (K i) (V i)) (d : ∀ i, L i →ₗ⁅ℝ⁆ Module.End ℂ (V i))
    (p : ∀ i, g →ₗ[ℝ] L i) (hp : Function.Surjective (fun X i ↦ p i X))
    (D : g →ₗ⁅ℝ⁆ Module.End ℂ (⨂[ℂ] i, V i))
    (hD : ∀ X, D X = ∑ i, piTensorFactorAlgHom i (d i (p i X))) :
    IsUnitarizable (externalPiTensorProduct ρ) D ↔ ∀ i, IsUnitarizable (ρ i) (d i) := by
  constructor
  · rintro ⟨C, hK, hL⟩ i
    choose u hu using fun j : ι ↦ exists_ne (0 : V j)
    let f := (PiTensorProduct.tprod ℂ).toLinearMap u i
    have hf (x : V i) : f x = PiTensorProduct.tprod ℂ (Function.update u i x) := rfl
    have hfinj : Function.Injective f := by
      intro x y h
      apply sub_eq_zero.mp
      by_contra hxy
      have hz : f (x - y) = 0 := by rw [map_sub, h, sub_self]
      apply piTensor_tprod_ne_zero (Function.update u i (x - y)) _ (hf _ ▸ hz)
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using hxy
      · simpa only [Function.update_of_ne hji] using hu j
    have hact (A : Module.End ℂ (V i)) (x : V i) :
        piTensorFactorAlgHom i A (f x) = f (A x) := by
      simp only [hf, piTensorFactorAlgHom_tprod, Function.update_self, Function.update_idem]
    refine ⟨pullbackInnerProduct C f hfinj, ?_, ?_⟩
    · intro k x y
      change C.inner (f (ρ i k x)) (f (ρ i k y)) = C.inner (f x) (f y)
      simpa only [externalPiTensorProduct_mulSingle, hact] using hK (Pi.mulSingle i k) (f x) (f y)
    · intro X x y
      obtain ⟨Y, hY⟩ := hp (Pi.single i X)
      have hYi : p i Y = X := (congrFun hY i).trans (Pi.single_eq_same i X)
      have hDY : D Y = piTensorFactorAlgHom i (d i X) := by
        rw [hD, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [hYi]
        · intro j _ hj
          have hYj : p j Y = 0 := (congrFun hY j).trans (Pi.single_eq_of_ne hj X)
          rw [hYj, map_zero, map_zero]
      change C.inner (f (d i X x)) (f y) + C.inner (f x) (f (d i X y)) = 0
      simpa only [hDY, hact] using hL Y (f x) (f y)
  · intro hall
    choose c hcK hcL using hall
    obtain ⟨C, hC⟩ := exists_piTensorProductInnerProductCore c
    let W := ⨂[ℂ] i, V i
    let : NormedAddCommGroup W := C.toNormedAddCommGroup
    let : InnerProductSpace ℂ W := InnerProductSpace.ofCore C.toCore
    have hAddLeft (x y z : W) :
        inner ℂ (x + y) z = inner ℂ x z + inner ℂ y z := C.add_left x y z
    have hAddRight (x y z : W) :
        inner ℂ x (y + z) = inner ℂ x y + inner ℂ x z :=
      InnerProductSpace.Core.inner_add_right (c := C.toCore) x y z
    have hSumLeft (v : ι → W) (w : W) :
        inner ℂ (∑ i, v i) w = ∑ i, inner ℂ (v i) w :=
      sum_inner Finset.univ v w
    have hSumRight (v : W) (w : ι → W) :
        inner ℂ v (∑ i, w i) = ∑ i, inner ℂ v (w i) :=
      inner_sum Finset.univ w v
    have hK (k : ∀ i, K i) (v w : ∀ i, V i) :
        inner ℂ (externalPiTensorProduct ρ k (PiTensorProduct.tprod ℂ v))
          (externalPiTensorProduct ρ k (PiTensorProduct.tprod ℂ w)) =
        inner ℂ (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) := by
      change C.inner
          (PiTensorProduct.map (fun i ↦ ρ i (k i)) (PiTensorProduct.tprod ℂ v))
          (PiTensorProduct.map (fun i ↦ ρ i (k i)) (PiTensorProduct.tprod ℂ w)) = _
      simp only [PiTensorProduct.map_tprod, hC, hcK]
    have hL (X : g) (v w : ∀ i, V i) :
        inner ℂ (D X (PiTensorProduct.tprod ℂ v)) (PiTensorProduct.tprod ℂ w) +
          inner ℂ (PiTensorProduct.tprod ℂ v) (D X (PiTensorProduct.tprod ℂ w)) = 0 := by
      simp only [hD, LinearMap.sum_apply, hSumLeft, hSumRight, piTensorFactorAlgHom_tprod,
        ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      let t (j : ι) := (c j).inner (v j) (w j)
      let r := ∏ j ∈ Finset.univ.erase i, t j
      have hleft : inner ℂ
          (PiTensorProduct.tprod ℂ (Function.update v i (d i (p i X) (v i))))
          (PiTensorProduct.tprod ℂ w) = (c i).inner (d i (p i X) (v i)) (w i) * r := by
        change C.inner _ _ = _
        rw [hC, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        apply congrArg ((c i).inner (d i (p i X) (v i)) (w i) * ·)
        exact Finset.prod_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      have hright : inner ℂ (PiTensorProduct.tprod ℂ v)
          (PiTensorProduct.tprod ℂ (Function.update w i (d i (p i X) (w i)))) =
          (c i).inner (v i) (d i (p i X) (w i)) * r := by
        change C.inner _ _ = _
        rw [hC, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        apply congrArg ((c i).inner (v i) (d i (p i X) (w i)) * ·)
        exact Finset.prod_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hleft, hright, ← add_mul, hcL, zero_mul]
    refine ⟨C, ?_, ?_⟩
    · intro k x y
      change inner ℂ (externalPiTensorProduct ρ k x) (externalPiTensorProduct ρ k y) = inner ℂ x y
      induction x using PiTensorProduct.induction_on with
      | add x z hx hz => simp only [map_add, hAddLeft, hx, hz]
      | smul_tprod a v =>
        induction y using PiTensorProduct.induction_on with
        | add y z hy hz => simp only [map_add, hAddRight, hy, hz]
        | smul_tprod b w => simp only [map_smul, inner_smul_left, inner_smul_right, hK]
    · intro X x y
      change inner ℂ (D X x) y + inner ℂ x (D X y) = 0
      induction x using PiTensorProduct.induction_on with
      | add x z hx hz =>
        simp only [map_add, hAddLeft, add_add_add_comm, hx, hz, add_zero]
      | smul_tprod a v =>
        induction y using PiTensorProduct.induction_on with
        | add y z hy hz =>
          simp only [map_add, hAddRight, add_add_add_comm, hy, hz, add_zero]
        | smul_tprod b w =>
          simp only [map_smul, inner_smul_left, inner_smul_right, ← mul_add, hL, mul_zero]

end Invariance

end Langlands.RealCoveringGroups
