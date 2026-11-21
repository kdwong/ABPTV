import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalPiTensorDecomposition
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Equivariant functions on a finite product of groups -/

noncomputable section

open Representation
open scoped TensorProduct PiTensorProduct

namespace Langlands.RealCoveringGroups

private theorem splitTensor_map {ι : Type*} [DecidableEq ι]
    {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (ev : ∀ j, U j →ₗ[ℂ] V j) (x : ⨂[ℂ] j, U j) :
    PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i (PiTensorProduct.map ev x) =
      TensorProduct.map (PiTensorProduct.map (fun j : ({i}ᶜ : Set ι) ↦ ev j)) (ev i)
        (PiTensorProduct.equivPiTensorComplSingletonTensor ℂ U i x) := by
  let eU := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ U i
  let eV := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
  let T := TensorProduct.map (PiTensorProduct.map (fun j : ({i}ᶜ : Set ι) ↦ ev j)) (ev i)
  suffices h : eV.toLinearMap.comp (PiTensorProduct.map ev) = T.comp eU.toLinearMap from
    DFunLike.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    eV, eU, T, PiTensorProduct.map_tprod, PiTensorProduct.equivPiTensorComplSingletonTensor_tprod,
    TensorProduct.map_tmul]
  rfl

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
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card ι = n := ⟨_, rfl⟩
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := (Nat.card_eq_zero.1 hn).resolve_right <| Finite.not_infinite ‹_›
    let a (i : ι) : A i := isEmptyElim i
    let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := U) ι
    let e' := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := V) ι
    have he : e'.toLinearMap.comp (PiTensorProduct.map (fun i ↦ ev i (a i))) = e.toLinearMap := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e, e', PiTensorProduct.map_tprod, PiTensorProduct.isEmptyEquiv_apply_tprod]
    apply e.injective
    have h := DFunLike.congr_fun he x
    change e' (PiTensorProduct.map (fun i ↦ ev i (a i)) x) = e x at h
    rw [hz, map_zero] at h
    exact h.symm.trans (map_zero e).symm
  | succ n ih =>
    classical
    have : Nonempty ι := ((Nat.card_pos_iff (α := ι)).1 (by omega)).1
    let i : ι := Classical.arbitrary ι
    let C := (↑(({i}ᶜ : Set ι)))
    let e := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ U i
    let e' := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
    have hC : Nat.card C = n := Set.ncard_compl_of_ncard_eq_add _ (by simpa [C])
    let U₀ := ⨂[ℂ] j : C, U j
    let V₀ := ⨂[ℂ] j : C, V j
    let F (a : ∀ j : C, A j) : U₀ →ₗ[ℂ] V₀ :=
      PiTensorProduct.map (fun j : C ↦ ev j (a j))
    have hF (y : U₀) (hy : ∀ a, F a y = 0) : y = 0 :=
      ih (fun j : C ↦ ev j) (fun j ↦ hsep j) y hy hC
    have hsep₂ (a : ∀ j : C, A j) (b : A i) :
        TensorProduct.map (F a) (ev i b) (e x) = 0 := by
      let c := Function.subtypeNeLift i a b
      have hc (j : C) : c j = a j := Function.subtypeNeLift_of_neq i a b j j.property
      have hci : c i = b := Function.subtypeNeLift_self i a b
      calc
        _ = TensorProduct.map (PiTensorProduct.map (fun j : C ↦ ev j (c j))) (ev i (c i))
            (e x) := by
          simp only [F, hc, hci]
          rfl
        _ = e' (PiTensorProduct.map (fun j ↦ ev j (c j)) x) :=
          (splitTensor_map (U := U) (V := V) i (fun j ↦ ev j (c j)) x).symm
        _ = 0 := by rw [hz, map_zero]
    have hleft (a : ∀ j : C, A j) :
        TensorProduct.map (F a) (LinearMap.id : U i →ₗ[ℂ] U i) (e x) = 0 := by
      let N : U₀ ⊗[ℂ] U i →ₗ[ℂ] V₀ ⊗[ℂ] U i := TensorProduct.map (F a) LinearMap.id
      let w := N (e x)
      let swap := TensorProduct.comm ℂ V₀ (U i)
      have hswap : swap w = 0 := by
        refine tensor_map_left_eq_zero_of_evaluations (E := V₀) (ev i) (hsep i) (swap w) ?_
        intro b
        let M : V₀ ⊗[ℂ] U i →ₗ[ℂ] V₀ ⊗[ℂ] V i := TensorProduct.map LinearMap.id (ev i b)
        have hMN : M.comp N = TensorProduct.map (F a) (ev i b) := by
          apply TensorProduct.ext'
          intro u v
          simp only [M, N, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        have hM : M w = 0 :=
          (LinearMap.congr_fun hMN (e x)).trans (hsep₂ a b)
        calc
          _ = TensorProduct.comm ℂ V₀ (V i) (M w) := TensorProduct.map_comm _ _ _
          _ = 0 := by rw [hM, map_zero]
      exact swap.map_eq_zero_iff.mp hswap
    exact e.map_eq_zero_iff.mp
      (tensor_map_left_eq_zero_of_evaluations (E := U i) F hF (e x) hleft)

section Pointwise

variable {ι : Type*} {G B V : ι → Type*}
  [∀ i, Group (G i)] [∀ i, Group (B i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (φ : ∀ i, B i →* G i) (σ : ∀ i, Representation ℂ (B i) (V i))

local notation "P" => externalPiTensorProduct (fun i ↦ coind (φ i) (σ i))
local notation "Q" => coind (MonoidHom.piMap φ) (externalPiTensorProduct σ)
local notation "W" i => coindV (φ i) (σ i)
local notation "Q₀" => coindV (MonoidHom.piMap φ) (externalPiTensorProduct σ)

private def evalPiCoinduced (g : ∀ i, G i) :
    MultilinearMap ℂ (fun i ↦ W i) (⨂[ℂ] i, V i) :=
  (PiTensorProduct.tprod ℂ).compLinearMap (fun i ↦
    (LinearMap.proj (g i)).comp (W i).subtype)

private def coinducedPiProductMultilinear : MultilinearMap ℂ (fun i ↦ W i) Q₀ where
  toFun f := ⟨fun g ↦ evalPiCoinduced φ σ g f, fun b g ↦ by
    change PiTensorProduct.tprod ℂ (fun i ↦ (f i).val (φ i (b i) * g i)) =
      PiTensorProduct.map (fun i ↦ σ i (b i)) (PiTensorProduct.tprod ℂ (fun i ↦ (f i).val (g i)))
    rw [PiTensorProduct.map_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i ↦ (f i).property (b i) (g i))⟩
  map_update_add' := by
    intro _ x i f h
    exact Subtype.ext (funext fun g ↦ (evalPiCoinduced φ σ g).map_update_add x i f h)
  map_update_smul' := by
    intro _ x i c f
    exact Subtype.ext (funext fun g ↦ (evalPiCoinduced φ σ g).map_update_smul x i c f)

/-- The tensor of the values of equivariant functions defines an
intertwiner to the induced functions of the product group.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def coinducedPiProductIntertwiner : Representation.IntertwiningMap P Q :=
  ⟨PiTensorProduct.lift (coinducedPiProductMultilinear φ σ), fun g ↦ by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    change PiTensorProduct.lift _ (PiTensorProduct.map (fun i ↦ coind (φ i) (σ i) (g i))
        (PiTensorProduct.tprod ℂ f)) = Q g (PiTensorProduct.lift _ (PiTensorProduct.tprod ℂ f))
    rw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
    rfl⟩

/-- The induced tensor intertwiner evaluates on pure tensors by the
tensor of the individual function values.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem coinducedPiProductIntertwiner_tprod (f : ∀ i, W i) (x : ∀ i, G i) :
    (coinducedPiProductIntertwiner φ σ (PiTensorProduct.tprod ℂ f)).val x =
      PiTensorProduct.tprod ℂ (fun i ↦ (f i).val (x i)) := by
  change (PiTensorProduct.lift (coinducedPiProductMultilinear φ σ) (PiTensorProduct.tprod ℂ f)).val x =
    _
  rw [PiTensorProduct.lift.tprod]
  rfl

/-- For finitely many factors, pointwise tensor evaluation is injective
on the tensor product of the equivariant-function spaces.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem coinducedPiProductIntertwiner_injective [Finite ι] :
    Function.Injective (coinducedPiProductIntertwiner φ σ) := by
  let T := (coinducedPiProductIntertwiner φ σ).toLinearMap
  change Function.Injective T
  intro u v huv
  apply sub_eq_zero.mp
  let f := u - v
  change f = 0
  have hf : T f = 0 := by
    change T (u - v) = 0
    rw [map_sub, huv, sub_self]
  let ev (i : ι) (x : G i) : (W i) →ₗ[ℂ] V i := (LinearMap.proj x).comp (W i).subtype
  have hsep (i : ι) (u : W i) (hu : ∀ x, ev i x u = 0) : u = 0 :=
    Subtype.ext (funext hu)
  refine piTensor_map_eq_zero_of_evaluations ev hsep f ?_
  intro x
  let ex : Q₀ →ₗ[ℂ] (⨂[ℂ] i, V i) := (LinearMap.proj x).comp (Q₀).subtype
  have he : PiTensorProduct.map (fun i ↦ ev i (x i)) = ex.comp T := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro u
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod]
    exact (coinducedPiProductIntertwiner_tprod φ σ u x).symm
  rw [he, LinearMap.comp_apply, hf, map_zero]

end Pointwise

/-- A family of intertwiners gives the tensor of the intertwiners between
the external actions.

Blueprint: unitary_shimura.tensor_product_irreducibility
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

end Langlands.RealCoveringGroups
