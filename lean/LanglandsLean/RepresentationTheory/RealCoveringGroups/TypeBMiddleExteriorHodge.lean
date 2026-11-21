import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorTensorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorFixedSupport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalHodgeOperator
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # The Hodge action in the joint maximal exterior degrees of type B

Home node: unitary_shimura.type_b_middle_exterior_hodge.
-/

noncomputable section

open Matrix Module Representation Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "I" => (Unit ⊕ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "SO[" L "]" => (Matrix.specialOrthogonalGroup L ℝ : Type _)
local notation "W[" X "," k "]" => (⋀[ℂ]^k (X → ℂ))
local notation "V[" r "," s "]" => (W[I,r] ⊗[ℂ] W[J,s])
local notation "B[" r "," s "]" => Basis.tensorProduct
  (Basis.exteriorPower r (Pi.basisFun ℂ IL)) (Basis.exteriorPower s (Pi.basisFun ℂ J))
set_option quotPrecheck false in
local notation "e" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer e
local notation "ρ[" r "," s "]" => typeBExteriorTensorRepresentation (J := J) r s

local instance typeBMiddleHodgeTensorModule (r s : ℕ) : Module ℂ V[r,s] := TensorProduct.instModule

local instance typeBMiddleHodgeTensorAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The Hodge operator on the even-dimensional factor of the odd orthogonal product
in the joint maximal exterior degrees.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
def typeBExteriorHodge (k : ℕ) (additional : Bool) :
    Module.End ℂ V[k + additional.toNat,k] :=
  match additional with
  | false => TensorProduct.map LinearMap.id (orthogonalHodgeOperator (ι := J) k)
  | true => TensorProduct.map (orthogonalHodgeOperator (ι := IL) (k + 1)) LinearMap.id

private theorem hodge_map_sq {X : Type*} [Fintype X] [LinearOrder X] {k : ℕ}
    (h : k + k = Fintype.card X) :
    (orthogonalHodgeOperator (ι := X) k).comp (orthogonalHodgeOperator k) =
      (-1 : ℂ)^k • (LinearMap.id : Module.End ℂ W[X,k]) := by
  apply LinearMap.ext
  intro y
  exact orthogonalHodgeOperator_sq h y

omit [LinearOrder J] in
private theorem card_left_even (k : ℕ) (h : Fintype.card J = 2 * k + 1) :
    k + 1 + (k + 1) = Fintype.card IL := by
  change _ = Fintype.card (Unit ⊕ J)
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

/- The Hodge operator commutes with the full compact product. -/
set_option backward.isDefEq.respectTransparency false in
theorem typeBExteriorHodge_commutes_compact (k : ℕ) (additional : Bool)
    (h : Fintype.card J = 2 * k + additional.toNat) (g : SO[I] × SO[J]) (x : V[k + additional.toNat,k]) :
    typeBExteriorHodge k additional (orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + additional.toNat) k g x) =
      orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + additional.toNat) k g (typeBExteriorHodge k additional x) := by
  have he : (typeBExteriorHodge (J := J) k additional).comp (orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + additional.toNat) k g) =
      (orthogonalProductExteriorRepresentation (P := IL) (Q := J) (k + additional.toNat) k g).comp (typeBExteriorHodge k additional) := by
    cases additional with
    | false =>
      have h' : k + k = Fintype.card J := by simpa [two_mul] using h.symm
      let P := compactExteriorPowerRepresentation (ι := I) k g.1
      let Q := compactExteriorPowerRepresentation (ι := J) k g.2
      let H := orthogonalHodgeOperator (ι := J) k
      have hH : H.comp Q = Q.comp H := by
        apply LinearMap.ext
        intro y
        exact orthogonalHodgeOperator_intertwines h' g.2 y
      change (TensorProduct.map LinearMap.id H).comp (TensorProduct.map P Q) =
        (TensorProduct.map P Q).comp (TensorProduct.map LinearMap.id H)
      simp only [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, hH]
    | true =>
      have h' : k + 1 + (k + 1) = Fintype.card IL := card_left_even k h
      let P := compactExteriorPowerRepresentation (ι := IL) (k + 1) g.1
      let Q := compactExteriorPowerRepresentation (ι := J) k g.2
      let H := orthogonalHodgeOperator (ι := IL) (k + 1)
      have hH : H.comp P = P.comp H := by
        apply LinearMap.ext
        intro y
        exact orthogonalHodgeOperator_intertwines h' g.1 y
      change (TensorProduct.map H LinearMap.id).comp (TensorProduct.map P Q) =
        (TensorProduct.map P Q).comp (TensorProduct.map H LinearMap.id)
      simp only [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, hH]
  exact LinearMap.congr_fun he x

set_option backward.isDefEq.respectTransparency false in
/-- In joint maximal degree the square of the exterior Hodge operator is
`(-1)^r`, where `r` is the left exterior degree.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
theorem typeBExteriorHodge_sq (k : ℕ) (additional : Bool)
    (h : Fintype.card J = 2 * k + additional.toNat) (x : V[k + additional.toNat,k]) :
    typeBExteriorHodge k additional (typeBExteriorHodge k additional x) =
      (-1 : ℂ) ^ (k + additional.toNat) • x := by
  have he : (typeBExteriorHodge (J := J) k additional).comp (typeBExteriorHodge k additional) =
      (-1 : ℂ) ^ (k + additional.toNat) • (LinearMap.id : Module.End ℂ V[k + additional.toNat,k]) := by
    cases additional with
    | false =>
      have h' : k + k = Fintype.card J := by simpa [two_mul] using h.symm
      rw [typeBExteriorHodge, ← TensorProduct.map_comp, LinearMap.id_comp, hodge_map_sq h',
        TensorProduct.map_smul_right, TensorProduct.map_id]
      rfl
    | true =>
      have h' : k + 1 + (k + 1) = Fintype.card IL := card_left_even k h
      rw [typeBExteriorHodge, ← TensorProduct.map_comp, LinearMap.id_comp, hodge_map_sq h',
        TensorProduct.map_smul_left, TensorProduct.map_id]
      rfl
  exact LinearMap.congr_fun he x

set_option backward.isDefEq.respectTransparency false in
/-- The exterior Hodge operator at the joint maximal degrees commutes with
the compact split normalizer.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
theorem typeBExteriorHodge_commutes (k : ℕ) (additional : Bool)
    (h : Fintype.card J = 2 * k + additional.toNat) (g : N) (x : V[k + additional.toNat,k]) :
    typeBExteriorHodge k additional (ρ[k + additional.toNat,k] g x) =
      ρ[k + additional.toNat,k] g (typeBExteriorHodge k additional x) := by
  exact typeBExteriorHodge_commutes_compact k additional h g.val x
set_option backward.isDefEq.respectTransparency false in
/-- The middle Hodge eigenspace in the joint maximal exterior degrees is stable
under the compact split normalizer.

Blueprint: unitary_shimura.type_b_middle_exterior_hodge
-/
def typeBMiddleHodgeSubrepresentation (k : ℕ) (additional : Bool)
    (h : Fintype.card J = 2 * k + additional.toNat) (a : ℂ) :
    Subrepresentation ρ[k + additional.toNat,k] where
  toSubmodule := (typeBExteriorHodge (J := J) k additional).eigenspace a
  apply_mem_toSubmodule := by
    intro g x hx
    apply Module.End.mem_eigenspace_iff.mpr
    have he := typeBExteriorHodge_commutes (J := J) k additional h (show N from g) x
    exact he.trans (by rw [Module.End.mem_eigenspace_iff.mp hx, map_smul])

set_option backward.isDefEq.respectTransparency false in
theorem typeBExteriorHodge_right_basis (k : ℕ) (h : k + k = Fintype.card J)
    (S : powersetCard IL k) (T : powersetCard J k) :
    typeBExteriorHodge k false (B[k,k] (S, T)) =
      orthogonalHodgeSign h T • B[k,k] (S, powersetCard.compl h T) := by
  simp only [typeBExteriorHodge, Basis.tensorProduct_apply', TensorProduct.map_tmul,
    LinearMap.id_apply, orthogonalHodgeOperator_basis h, TensorProduct.tmul_smul]

set_option backward.isDefEq.respectTransparency false in
theorem typeBExteriorHodge_left_basis (k : ℕ) (h : k + 1 + (k + 1) = Fintype.card IL)
    (S : powersetCard IL (k + 1)) (T : powersetCard J k) :
    typeBExteriorHodge k true (B[k + 1,k] (S, T)) =
      orthogonalHodgeSign h S • B[k + 1,k] (powersetCard.compl h S, T) := by
  simp only [typeBExteriorHodge, Basis.tensorProduct_apply', TensorProduct.map_tmul, LinearMap.id_apply]
  have he := congrArg (fun v : W[IL,k + 1] ↦
    v ⊗ₜ[ℂ] Basis.exteriorPower k (Pi.basisFun ℂ J) T) (orthogonalHodgeOperator_basis h S)
  rw [← TensorProduct.smul_tmul'] at he
  exact he

end Langlands.RealCoveringGroups
