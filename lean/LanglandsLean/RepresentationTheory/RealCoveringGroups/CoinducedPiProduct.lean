import LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductIrreducibility
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Equivariant functions on a finite product of groups -/

noncomputable section

open Representation
open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- Tensor products of separating families of linear maps separate vectors
of the indexed tensor product.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem piTensor_map_eq_zero_of_evaluations
    {ι : Type*} [Finite ι] {A U V : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ev : ∀ i, A i → U i →ₗ[ℂ] V i)
    (hsep : ∀ i u, (∀ a, ev i a u = 0) → u = 0)
    (x : ⨂[ℂ] i, U i)
    (hz : ∀ a : (∀ i, A i), PiTensorProduct.map (fun i ↦ ev i (a i)) x = 0) :
    x = 0 := by
  classical
  obtain ⟨S, y, hS, rfl⟩ : ∃ (S : ∀ i, Submodule ℂ (U i)) (y : ⨂[ℂ] i, S i),
      (∀ i, FiniteDimensional ℂ (S i)) ∧ PiTensorProduct.mapIncl S y = x := by
    clear hz
    induction x using PiTensorProduct.induction_on with
    | smul_tprod z v =>
      refine ⟨fun i ↦ ℂ ∙ v i, z • PiTensorProduct.tprod ℂ (fun i ↦
        ⟨v i, Submodule.mem_span_singleton_self (v i)⟩), fun i ↦ inferInstance, ?_⟩
      rw [map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod] <;> rfl
    | add u v hu hv =>
      obtain ⟨P, u, hP, rfl⟩ := hu
      obtain ⟨Q, v, hQ, rfl⟩ := hv
      let (i : ι) : FiniteDimensional ℂ (P i) := hP i
      let (i : ι) : FiniteDimensional ℂ (Q i) := hQ i
      let R (i : ι) := P i ⊔ Q i
      let jP (i : ι) := Submodule.inclusion (show P i ≤ R i from le_sup_left)
      let jQ (i : ι) := Submodule.inclusion (show Q i ≤ R i from le_sup_right)
      refine ⟨R, PiTensorProduct.map jP u + PiTensorProduct.map jQ v, fun i ↦ inferInstance, ?_⟩
      simp only [PiTensorProduct.mapIncl, map_add, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
        jP, jQ, Submodule.subtype_comp_inclusion]
  let (i : ι) : FiniteDimensional ℂ (S i) := hS i
  let f (i : ι) (w : A i × Module.Dual ℂ (V i)) : Module.Dual ℂ (S i) :=
    w.2.comp ((ev i w.1).comp (S i).subtype)
  have hspan (i : ι) : Submodule.span ℂ (Set.range (f i)) = ⊤ := by
    let P := Submodule.span ℂ (Set.range (f i))
    have hP : P.dualCoannihilator = ⊥ := by
      apply eq_bot_iff.mpr
      intro u hu
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply hsep i
      intro a
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro ℓ
      exact (Submodule.mem_dualCoannihilator u).mp hu (f i (a, ℓ))
        (Submodule.subset_span (Set.mem_range_self _))
    change P = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P), hP, Submodule.dualAnnihilator_bot]
  let b (i : ι) := Module.Basis.ofSpan (hspan i).ge
  let e : (⨂[ℂ] i, Module.Dual ℂ (S i)) →ₗ[ℂ] ℂ :=
    (Module.Dual.eval ℂ _ y).comp PiTensorProduct.dualDistrib
  have he : e = 0 := by
    apply (Basis.piTensorProduct b).ext
    intro j
    choose w hw using fun i ↦ Module.Basis.ofSpan_subset (hspan i).ge
      (Set.mem_range_self (j i))
    rw [Basis.piTensorProduct_apply, LinearMap.zero_apply]
    change PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ (fun i ↦ b i (j i))) y = 0
    rw [show (fun i ↦ b i (j i)) = (fun i ↦ f i (w i)) from funext fun i ↦ (hw i).symm]
    simp only [PiTensorProduct.dualDistrib, LinearMap.comp_apply, LinearMap.compRight_apply,
      PiTensorProduct.piTensorHomMap_tprod_eq_map]
    have hz' : PiTensorProduct.map (fun i ↦ (ev i (w i).1).comp (S i).subtype) y = 0 := by
      rw [PiTensorProduct.map_comp, LinearMap.comp_apply]
      exact hz (fun i ↦ (w i).1)
    letI := Fintype.ofFinite ι
    change (PiTensorProduct.constantBaseRingEquiv ι ℂ)
      (PiTensorProduct.map (fun i ↦ f i (w i)) y) = 0
    rw [PiTensorProduct.map_comp, LinearMap.comp_apply, hz', map_zero, map_zero]
  have hy : y = 0 := (Module.forall_dual_apply_eq_zero_iff ℂ y).mp fun ℓ ↦ by
    obtain ⟨z, rfl⟩ := (PiTensorProduct.dualDistribEquiv (R := ℂ) (M := fun i ↦ S i)).surjective ℓ
    exact DFunLike.congr_fun he z
  rw [hy, map_zero]

section Pointwise

variable {ι W : Type*} {G B K V : ι → Type*}
  [∀ i, Group (G i)] [∀ i, Group (B i)] [∀ i, Group (K i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [AddCommGroup W] [Module ℂ W]
  (φ : ∀ i, B i →* G i) (k : ∀ i, K i →* G i)
  (σ : ∀ i, Representation ℂ (B i) (V i))
  (τ : Representation ℂ (∀ i, B i) W)
  (a : Representation.Equiv (externalPiTensorProduct σ) τ)

local notation "P" => externalPiTensorProduct (fun i ↦ MonoidHom.comp (coind (φ i) (σ i)) (k i))
local notation "Q" => MonoidHom.comp (coind (MonoidHom.piMap φ) τ) (MonoidHom.piMap k)
local notation "F" i => coindV (φ i) (σ i)

private def evalPiCoinduced (x : ∀ i, G i) : MultilinearMap ℂ (fun i ↦ F i) W :=
  a.toLinearEquiv.toLinearMap.compMultilinearMap <|
    (PiTensorProduct.tprod ℂ).compLinearMap (fun i ↦ (LinearMap.proj (x i)).comp (F i).subtype)

private def piCoinducedMultilinear :
    MultilinearMap ℂ (fun i ↦ F i) (coindV (MonoidHom.piMap φ) τ) where
  toFun f := ⟨fun x ↦ evalPiCoinduced φ σ τ a x f, fun b x ↦ by
    change a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val (φ i (b i) * x i))) =
      τ b (a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val (x i))))
    calc
      _ = a (PiTensorProduct.tprod ℂ (fun i ↦ σ i (b i) ((f i).val (x i)))) :=
        congrArg (fun v ↦ a (PiTensorProduct.tprod ℂ v))
          (funext fun i ↦ (f i).property (b i) (x i))
      _ = _ := by
        rw [← PiTensorProduct.map_tprod (fun i ↦ σ i (b i)) (fun i ↦ (f i).val (x i))]
        exact a.toIntertwiningMap.isIntertwining _ _ b _⟩
  map_update_add' x i f h :=
    Subtype.ext (funext fun g ↦ (evalPiCoinduced φ σ τ a g).map_update_add x i f h)
  map_update_smul' x i c f :=
    Subtype.ext (funext fun g ↦ (evalPiCoinduced φ σ τ a g).map_update_smul x i c f)

/-- Pointwise tensor evaluation in the prescribed inducing coefficients
intertwines the compact actions.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def pointwisePiCoinducedMap : Representation.IntertwiningMap P Q :=
  ⟨PiTensorProduct.lift (piCoinducedMultilinear φ σ τ a), fun u ↦ by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    change PiTensorProduct.lift _ (PiTensorProduct.map (fun i ↦ coind (φ i) (σ i) (k i (u i)))
        (PiTensorProduct.tprod ℂ f)) = Q u (PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ f))
    rw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    rfl⟩

/-- On pure tensors, the intertwiner is pointwise evaluation followed by
the equivalence of the inducing coefficients.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem pointwisePiCoinducedMap_tprod (f : ∀ i, F i) (x : ∀ i, G i) :
    (pointwisePiCoinducedMap φ k σ τ a (PiTensorProduct.tprod ℂ f)).val x =
      a (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val (x i))) := by
  exact congrArg (fun g : coindV (MonoidHom.piMap φ) τ ↦ g.val x)
    (PiTensorProduct.lift.tprod (φ := piCoinducedMultilinear φ σ τ a) f)

end Pointwise

end Langlands.RealCoveringGroups
