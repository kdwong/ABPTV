import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductIrreducibility
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Irreducibility of a finite external tensor product -/

noncomputable section

open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

/-- The action of a product of groups on the indexed tensor product is
the tensor of the coordinate actions on pure tensors.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def externalPiTensorProduct {ι : Type*} {G V : ι → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (δ : ∀ i, Representation ℂ (G i) (V i)) :
    Representation ℂ (∀ i, G i) (⨂[ℂ] i, V i) :=
  PiTensorProduct.mapMonoidHom.comp
    { toFun := fun g i ↦ δ i (g i)
      map_one' := funext fun i ↦ (δ i).map_one
      map_mul' := fun g h ↦ funext fun i ↦ (δ i).map_mul (g i) (h i) }

/-- A family of intertwiners gives the tensor of the intertwiners between
the external actions.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def externalPiTensorProductMap {ι : Type*} {K U V : ι → Type*}
    [∀ i, Group (K i)] [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {ρ : ∀ i, Representation ℂ (K i) (U i)} {τ : ∀ i, Representation ℂ (K i) (V i)}
    (f : ∀ i, (ρ i).IntertwiningMap (τ i)) :
    (externalPiTensorProduct ρ).IntertwiningMap (externalPiTensorProduct τ) :=
  ⟨PiTensorProduct.map (fun i ↦ (f i).toLinearMap), fun k ↦ by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.map (fun i ↦ (f i).toLinearMap)
        (PiTensorProduct.map (fun i ↦ ρ i (k i)) (PiTensorProduct.tprod ℂ x)) =
      PiTensorProduct.map (fun i ↦ τ i (k i))
        (PiTensorProduct.map (fun i ↦ (f i).toLinearMap) (PiTensorProduct.tprod ℂ x))
    simp only [PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ)
      (funext fun i ↦ (f i).isIntertwining _ _ (k i) (x i))⟩

section FactorAlgebra

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- An endomorphism of the chosen factor acts on the tensor with all
remaining factors fixed.

Blueprint: harish_chandra.external_tensor_actions, unitary_shimura.tensor_product_irreducibility
-/
def piTensorFactorAlgHom (i : ι) : Module.End ℂ (V i) →ₐ[ℂ]
    Module.End ℂ (⨂[ℂ] j, V j) :=
  AlgHom.ofLinearMap
    ((PiTensorProduct.mapMultilinear ℂ V V).toLinearMap 1 i)
    (by
      change PiTensorProduct.map (Pi.mulSingle i 1) = 1
      rw [Pi.mulSingle_one]
      exact PiTensorProduct.map_one)
    (fun A B ↦ by
      change PiTensorProduct.map (Pi.mulSingle i (A * B)) =
        PiTensorProduct.map (Pi.mulSingle i A) * PiTensorProduct.map (Pi.mulSingle i B)
      rw [← PiTensorProduct.map_mul]
      congr 1
      exact (MonoidHom.mulSingle (fun i ↦ Module.End ℂ (V i)) i).map_mul A B)

@[simp]
theorem piTensorFactorAlgHom_apply (i : ι) (a : Module.End ℂ (V i)) :
    piTensorFactorAlgHom i a = PiTensorProduct.map (Pi.mulSingle i a) :=
  rfl

private theorem piTensorProduct_map_mem_of_factor_mem
    [Finite ι] (S : Submodule ℂ (⨂[ℂ] j, V j))
    (a : ∀ i, Module.End ℂ (V i))
    (hS : ∀ i x, x ∈ S → piTensorFactorAlgHom i (a i) x ∈ S)
    (x : ⨂[ℂ] j, V j) (hx : x ∈ S) :
    PiTensorProduct.map a x ∈ S := by
  let M : Submonoid (∀ i, Module.End ℂ (V i)) :=
    { carrier := {b | ∀ x ∈ S, PiTensorProduct.map b x ∈ S}
      one_mem' := by
        intro y hy
        change PiTensorProduct.map (fun i ↦ (1 : Module.End ℂ (V i))) y ∈ S
        rwa [PiTensorProduct.map_one, Module.End.one_apply]
      mul_mem' := by
        intro a b ha hb y hy
        change PiTensorProduct.map (fun i ↦ a i * b i) y ∈ S
        rw [PiTensorProduct.map_mul, Module.End.mul_apply]
        exact ha _ (hb _ hy) }
  exact (show a ∈ M from Submonoid.pi_mem_of_mulSingle_mem a (fun i ↦ hS i)) x hx

end FactorAlgebra

section Irreducibility

variable {ι : Type*} [Finite ι]
  {A V : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra ℂ (A i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, Module (A i) (V i)] [∀ i, IsScalarTower ℂ (A i) (V i)]
  [∀ i, IsSimpleModule (A i) (V i)]

set_option maxHeartbeats 700000 in
/-- An invariant subspace for the separate factor algebras of a finite
tensor is zero or the whole tensor when the factors are simple with
scalar endomorphism algebras.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem eq_bot_or_eq_top_of_piTensorProduct_invariant [DecidableEq ι]
    (hEnd : ∀ i (f : Module.End (A i) (V i)), ∃ c : ℂ, ∀ v, f v = c • v)
    (S : Submodule ℂ (⨂[ℂ] i, V i))
    (hS : ∀ i (a : A i) x, x ∈ S →
      piTensorFactorAlgHom i (Algebra.lsmul ℂ ℂ (V i) a) x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  classical
  by_cases hzero : S = ⊥
  · exact Or.inl hzero
  right
  obtain ⟨x, hx, hx₀⟩ := S.ne_bot_iff.mp hzero
  let b (i : ι) := Module.Free.chooseBasis ℂ (V i)
  let B := Basis.piTensorProduct b
  let r := B.repr x
  have hr : r ≠ 0 := fun h ↦ hx₀ (B.repr.injective (h.trans B.repr.map_zero.symm))
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hr
  have hj₀ := Finsupp.mem_support_iff.mp hj
  let op (a : ∀ i, A i) : Module.End ℂ (⨂[ℂ] i, V i) :=
    PiTensorProduct.map (fun i ↦ Algebra.lsmul ℂ ℂ (V i) (a i))
  have hop (a : ∀ i, A i) (y : ⨂[ℂ] i, V i) (hy : y ∈ S) : op a y ∈ S :=
    piTensorProduct_map_mem_of_factor_mem S _ (fun i ↦ hS i (a i)) y hy
  have hacts (i : ι) : ∃ a : A i, ∀ k ∈ r.support,
      a • b i (k i) = if k i = j i then b i (j i) else 0 := by
    let F : V i →ₗ[ℂ] V i := ((b i).coord (j i)).smulRight (b i (j i))
    let D : Module.End (Module.End (A i) (V i)) (V i) :=
      { toFun := F
        map_add' := F.map_add
        map_smul' := fun f v ↦ by
          obtain ⟨c, hc⟩ := hEnd i f
          change F (f v) = f (F v)
          simp only [hc, map_smul] }
    obtain ⟨a, ha⟩ := jacobson_density D (r.support.image (fun k ↦ b i (k i)))
    refine ⟨a, fun k hk ↦ ?_⟩
    have he := ha (b i (k i)) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    change F (b i (k i)) = a • b i (k i) at he
    rw [← he]
    by_cases h : k i = j i
    · simp [F, h]
    · simp [F, h, Ne.symm h]
  choose a ha using hacts
  have hopB (k) (hk : k ∈ r.support) : op a (B k) = if k = j then B j else 0 := by
    change op a (Basis.piTensorProduct b k) = _
    rw [Basis.piTensorProduct_apply]
    change PiTensorProduct.map (fun i ↦ Algebra.lsmul ℂ ℂ (V i) (a i))
      (PiTensorProduct.tprod ℂ (fun i ↦ b i (k i))) = _
    rw [PiTensorProduct.map_tprod]
    by_cases h : k = j
    · subst k
      rw [if_pos rfl]
      change _ = Basis.piTensorProduct b j
      rw [Basis.piTensorProduct_apply]
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext i
      exact (ha i j hj).trans (if_pos rfl)
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, k i ≠ j i := by
        by_contra! h'
        exact h (funext h')
      exact (PiTensorProduct.tprod ℂ).map_coord_zero i ((ha i k hk).trans (if_neg hi))
  have hsum (v : ⨂[ℂ] i, V i) :
      (∑ k ∈ (B.repr v).support, (B.repr v) k • B k) = v := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr v
  have hax : op a x = r j • B j := by
    calc
      _ = op a (∑ k ∈ r.support, r k • B k) := congrArg (op a) (hsum x).symm
      _ = ∑ k ∈ r.support, r k • op a (B k) := by simp only [map_sum, map_smul]
      _ = _ := by
        rw [Finset.sum_eq_single_of_mem j hj]
        · rw [hopB j hj, if_pos rfl]
        · intro k hk hkj
          rw [hopB k hk, if_neg hkj, smul_zero]
  have hjS : B j ∈ S := by
    have hy := hop a x hx
    rw [hax] at hy
    simpa [smul_smul, hj₀] using S.smul_mem (r j)⁻¹ hy
  have hB (k : ∀ i, Module.Free.ChooseBasisIndex ℂ (V i)) : B k ∈ S := by
    have hc (i : ι) : ∃ a : A i, a • b i (j i) = b i (k i) := by
      apply Submodule.mem_span_singleton.mp
      rw [IsSimpleModule.span_singleton_eq_top (A i) ((b i).ne_zero (j i))]
      exact Submodule.mem_top
    choose c hc using hc
    have he : op c (B j) = B k := by
      change op c (Basis.piTensorProduct b j) = Basis.piTensorProduct b k
      rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
      exact (PiTensorProduct.map_tprod _ _).trans (congrArg (PiTensorProduct.tprod ℂ) (funext hc))
    exact he ▸ hop c (B j) hjS
  apply top_unique
  intro y _
  rw [← hsum y]
  exact S.sum_mem (fun k _ ↦ S.smul_mem _ (hB k))

end Irreducibility

end Langlands.RealCoveringGroups
