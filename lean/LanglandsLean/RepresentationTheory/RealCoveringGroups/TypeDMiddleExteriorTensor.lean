import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalHodgeOperator
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetRepresentations

/-! # Middle exterior tensor multiplicities for the equal orthogonal product

Home node: unitary_shimura.type_d_middle_exterior_tensor.
-/

noncomputable section

open Matrix Module Representation Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "X[" k "]" => powersetCard J k
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "e[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ J)
local notation "b[" k "]" => Basis.tensorProduct e[k] e[k]
local notation "H[" k "]" => orthogonalHodgeOperator (ι := J) k
local notation "R[" k "]" => typeDExteriorTensorRepresentation (J := J) k
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction (J := J)).ker

local instance typeDMiddleExteriorTensorModule (k : ℕ) : Module ℂ V[k] := TensorProduct.instModule

local instance typeDMiddleExteriorTensorAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The Hodge operator on the first exterior factor.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
def typeDExteriorTensorHodgeLeft (k : ℕ) : Module.End ℂ V[k] :=
  TensorProduct.map H[k] LinearMap.id

/-- The Hodge operator on the second exterior factor.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
def typeDExteriorTensorHodgeRight (k : ℕ) : Module.End ℂ V[k] :=
  TensorProduct.map LinearMap.id H[k]

local notation "L[" k "]" => typeDExteriorTensorHodgeLeft (J := J) k
local notation "U[" k "]" => typeDExteriorTensorHodgeRight (J := J) k

private theorem compl_middle_involutive {k : ℕ} (h : k + k = Fintype.card J) (S : X[k]) :
    powersetCard.compl h (powersetCard.compl h S) = S :=
  Subtype.ext (compl_compl S.val)

private theorem compl_middle_ne [Nonempty J] {k : ℕ} (h : k + k = Fintype.card J) (S : X[k]) :
    powersetCard.compl h S ≠ S := by
  intro he
  obtain ⟨i⟩ := ‹Nonempty J›
  have hi := powersetCard.mem_compl (hm := h) (s := S) (a := i)
  rw [he] at hi
  tauto

private theorem sign_sq {k : ℕ} (h : k + k = Fintype.card J) (S : X[k]) :
    orthogonalHodgeSign h S * orthogonalHodgeSign h S = 1 := by
  rcases orthogonalHodgeSign_eq_one_or_neg_one h S with he | he <;> norm_num [he]

private theorem coord_hodgeRight {k : ℕ} (h : k + k = Fintype.card J)
    (x : V[k]) (S T : X[k]) :
    b[k].repr (U[k] x) (S, T) =
      orthogonalHodgeSign h (powersetCard.compl h T) *
        b[k].repr x (S, powersetCard.compl h T) := by
  let C := powersetCard.compl h
  have he : (b[k].coord (S, T)).comp U[k] =
      orthogonalHodgeSign h (C T) • b[k].coord (S, C T) := by
    apply b[k].ext
    rintro ⟨P, Q⟩
    have hm : U[k] (b[k] (P, Q)) = orthogonalHodgeSign h Q • b[k] (P, C Q) := by
      simp only [typeDExteriorTensorHodgeRight, Basis.tensorProduct_apply', TensorProduct.map_tmul,
        LinearMap.id_apply, orthogonalHodgeOperator_basis h, TensorProduct.tmul_smul]
      rfl
    have hc : C Q = T ↔ Q = C T := by
      exact ⟨fun hq ↦ (compl_middle_involutive h Q).symm.trans (congrArg C hq),
        fun hq ↦ (congrArg C hq).trans (compl_middle_involutive h T)⟩
    simp only [LinearMap.comp_apply, hm, map_smul, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hn : P = S ∧ Q = C T
    · obtain ⟨rfl, rfl⟩ := hn
      simp [C, compl_middle_involutive]
    · have hn' : ¬(P = S ∧ C Q = T) := fun hp ↦ hn ⟨hp.1, hc.mp hp.2⟩
      rw [if_neg hn, if_neg hn', mul_zero, mul_zero]
  exact LinearMap.congr_fun he x

private theorem coord_hodgeLeft {k : ℕ} (h : k + k = Fintype.card J)
    (x : V[k]) (S T : X[k]) :
    b[k].repr (L[k] x) (S, T) =
      orthogonalHodgeSign h (powersetCard.compl h S) *
        b[k].repr x (powersetCard.compl h S, T) := by
  let C := powersetCard.compl h
  have he : (b[k].coord (S, T)).comp L[k] =
      orthogonalHodgeSign h (C S) • b[k].coord (C S, T) := by
    apply b[k].ext
    rintro ⟨P, Q⟩
    have hm : L[k] (b[k] (P, Q)) = orthogonalHodgeSign h P • b[k] (C P, Q) := by
      simp only [typeDExteriorTensorHodgeLeft, Basis.tensorProduct_apply', TensorProduct.map_tmul,
        LinearMap.id_apply, orthogonalHodgeOperator_basis h, ← TensorProduct.smul_tmul']
      rfl
    have hc : C P = S ↔ P = C S := by
      exact ⟨fun hp ↦ (compl_middle_involutive h P).symm.trans (congrArg C hp),
        fun hp ↦ (congrArg C hp).trans (compl_middle_involutive h S)⟩
    simp only [LinearMap.comp_apply, hm, map_smul, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hn : P = C S ∧ Q = T
    · obtain ⟨rfl, rfl⟩ := hn
      simp [C, compl_middle_involutive]
    · have hn' : ¬(C P = S ∧ Q = T) := fun hp ↦ hn ⟨hc.mp hp.1, hp.2⟩
      rw [if_neg hn, if_neg hn', mul_zero, mul_zero]
  exact LinearMap.congr_fun he x

private theorem coord_hodgeProductDiagonal {k : ℕ} (h : k + k = Fintype.card J)
    (x : V[k]) (S : X[k]) :
    b[k].repr (L[k] (U[k] x)) (S, S) =
      b[k].repr x (powersetCard.compl h S, powersetCard.compl h S) := by
  rw [coord_hodgeLeft h, coord_hodgeRight h, ← mul_assoc, sign_sq, one_mul]

/-- The joint Hodge eigenspace in the compact Cartan fixed space of the equal
orthogonal exterior tensor.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
def typeDMiddleHodgeFixedSubspace (k : ℕ) (a b : ℂ) : Submodule ℂ V[k] :=
  Representation.invariants ((R[k]).comp (M).subtype) ⊓ (L[k]).eigenspace a ⊓ (U[k]).eigenspace b

private theorem hodgeRight_sq {k : ℕ} (h : k + k = Fintype.card J) (x : V[k]) :
    U[k] (U[k] x) = (-1 : ℂ)^k • x := by
  have he : (U[k]).comp U[k] = (-1 : ℂ)^k • (LinearMap.id : Module.End ℂ V[k]) := by
    have hH : (H[k]).comp H[k] = (-1 : ℂ)^k • (LinearMap.id : Module.End ℂ W[k]) := by
      apply LinearMap.ext
      intro y
      exact orthogonalHodgeOperator_sq h y
    rw [typeDExteriorTensorHodgeRight, ← TensorProduct.map_comp, LinearMap.id_comp,
      hH, TensorProduct.map_smul_right, TensorProduct.map_id]
  exact LinearMap.congr_fun he x

private theorem hodgeRight_left_commute {k : ℕ} (x : V[k]) :
    U[k] (L[k] x) = L[k] (U[k] x) := by
  have he : (U[k]).comp L[k] = (L[k]).comp U[k] := by
    simp only [typeDExteriorTensorHodgeRight, typeDExteriorTensorHodgeLeft,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  exact LinearMap.congr_fun he x

private def diagonalLift (k : ℕ) : (X[k] → ℂ) →ₗ[ℂ] V[k] :=
  (b[k]).equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun (p : X[k] × X[k]) ↦
      if p.1 = p.2 then LinearMap.proj p.1 else 0)

private theorem diagonalLift_coord (k : ℕ) (f : X[k] → ℂ) (S T : X[k]) :
    b[k].repr (diagonalLift k f) (S, T) = if S = T then f S else 0 := by
  change (b[k]).equivFun ((b[k]).equivFun.symm
    (LinearMap.pi (fun (p : X[k] × X[k]) ↦ if p.1 = p.2 then LinearMap.proj p.1 else 0) f))
    (S, T) = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split <;> rfl

private theorem middle_complement_coord (k : ℕ) (h : 2 * k = Fintype.card J)
    (hd : k + k = Fintype.card J) (f : X[k] → ℂ) (S : X[k]) :
    middleSubsetComplementOperator k h f S = f (powersetCard.compl hd S) := by
  change f (middleSubsetComplement k h S) = f (powersetCard.compl hd S)
  congr 1
  apply Subtype.ext
  ext i
  simp [middleSubsetComplement]

private theorem hodgeProduct_diagonalLift {k : ℕ} (h : 2 * k = Fintype.card J)
    (f : X[k] → ℂ) : L[k] (U[k] (diagonalLift k f)) =
      diagonalLift k (middleSubsetComplementOperator k h f) := by
  have hd : k + k = Fintype.card J := by simpa only [two_mul] using h
  let C := powersetCard.compl hd
  apply (b[k]).repr.injective
  apply Finsupp.ext
  rintro ⟨S, T⟩
  rw [coord_hodgeLeft hd, coord_hodgeRight hd, diagonalLift_coord, diagonalLift_coord]
  by_cases he : S = T
  · subst T
    rw [if_pos rfl, if_pos rfl, ← mul_assoc, sign_sq, one_mul]
    exact (middle_complement_coord k h hd f S).symm
  · rw [if_neg he, if_neg (fun hc : C S = C T ↦ he (C.injective hc)), mul_zero, mul_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem diagonalLift_mem_invariants {k : ℕ} (f : X[k] → ℂ) :
    diagonalLift k f ∈ Representation.invariants ((R[k]).comp (M).subtype) := by
  apply (mem_typeDExteriorTensor_invariants_iff_support k _).mpr
  rintro ⟨S, T⟩ hne
  left
  have hST : S = T := by
    by_contra he
    exact hne (by rw [diagonalLift_coord, if_neg he])
  exact congrArg Subtype.val hST

set_option backward.isDefEq.respectTransparency false in
private theorem hodgeRight_diagonalLift_mem_invariants {k : ℕ}
    (h : k + k = Fintype.card J) (f : X[k] → ℂ) :
    U[k] (diagonalLift k f) ∈ Representation.invariants ((R[k]).comp (M).subtype) := by
  apply (mem_typeDExteriorTensor_invariants_iff_support k _).mpr
  rintro ⟨S, T⟩ hne
  right
  have he : S = powersetCard.compl h T := by
    by_contra he
    exact hne (by rw [coord_hodgeRight h, diagonalLift_coord, if_neg he, mul_zero])
  have he' := congrArg (powersetCard.compl h) he
  rw [compl_middle_involutive] at he'
  exact congrArg Subtype.val he'.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem typeDMiddleHodgeFixedEquiv_aux [Nonempty J] (k : ℕ)
    (h : 2 * k = Fintype.card J) (a b : ℂ) (hb : b ≠ 0)
    (hbSq : b * b = (-1 : ℂ)^k) :
    ∃ F : (typeDMiddleHodgeFixedSubspace (J := J) k a b) ≃ₗ[ℂ]
        (middleSubsetComplementOperator (ι := J) k h).eigenspace (a * b),
      ∀ (x : typeDMiddleHodgeFixedSubspace (J := J) k a b) (S : X[k]),
        (F x).val S = b[k].repr x.val (S, S) := by
  let X := ↥X[k]
  let I := Representation.invariants ((R[k]).comp (M).subtype)
  let P := typeDMiddleHodgeFixedSubspace (J := J) k a b
  let Q := (middleSubsetComplementOperator (ι := J) k h).eigenspace (a * b)
  have hd : k + k = Fintype.card J := by simpa only [two_mul] using h
  let C := powersetCard.compl hd
  have eL (x : P) : L[k] x.val = a • x.val :=
    Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp x.property).1).2
  have eR (x : P) : U[k] x.val = b • x.val :=
    Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp x.property).2
  have eI (x : P) : x.val ∈ I := (Submodule.mem_inf.mp (Submodule.mem_inf.mp x.property).1).1
  let D := exteriorTensorDiagonal (ι := J) k
  have hD (x : P) : D x.val ∈ Q := by
    apply Module.End.mem_eigenspace_iff.mpr
    funext S
    rw [middle_complement_coord k h hd]
    change b[k].repr x.val (C S, C S) = (a * b) * b[k].repr x.val (S, S)
    rw [← coord_hodgeProductDiagonal hd x.val S, eR, map_smul, eL, smul_smul,
      mul_comm b a, map_smul, Finsupp.smul_apply, smul_eq_mul]
  let f : P →ₗ[ℂ] Q := (D.comp P.subtype).codRestrict Q hD
  have hfinj : Function.Injective f := by
    refine (LinearMap.ker_eq_bot (f := f)).mp ((Submodule.eq_bot_iff _).mpr ?_)
    intro x hx
    have hz (S : X) : b[k].repr x.val (S, S) = 0 :=
      congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) S
    apply Subtype.ext
    apply b[k].repr.injective
    apply Finsupp.ext
    rintro ⟨S, T⟩
    change b[k].repr x.val (S, T) = b[k].repr (0 : V[k]) (S, T)
    have h0 : b[k].repr (0 : V[k]) = 0 := (b[k]).repr.map_zero
    rw [h0, Finsupp.zero_apply]
    by_contra hn
    rcases (mem_typeDExteriorTensor_invariants_iff_support k x.val).mp (eI x) (S, T) hn with he | hc
    · have he' : S = T := Subtype.ext he
      subst T
      exact hn (hz S)
    · have hc' : T = C S := Subtype.ext hc
      subst T
      have hr := congrArg (fun y : V[k] ↦ b[k].repr y (S, C S)) (eR x)
      change b[k].repr (U[k] x.val) (S, C S) =
        b[k].repr (b • x.val) (S, C S) at hr
      rw [coord_hodgeRight hd, show powersetCard.compl hd (C S) = S from
        compl_middle_involutive hd S, hz S, mul_zero, map_smul, Finsupp.smul_apply,
        smul_eq_mul] at hr
      exact hn ((mul_eq_zero.mp hr.symm).resolve_left hb)
  have hfsurj : Function.Surjective f := by
    intro y
    let z := diagonalLift k y.val
    let u : V[k] := z + b⁻¹ • U[k] z
    have hy := Module.End.mem_eigenspace_iff.mp y.property
    have huI : u ∈ I :=
      I.add_mem (diagonalLift_mem_invariants y.val)
        (I.smul_mem _ (hodgeRight_diagonalLift_mem_invariants hd y.val))
    have huR : U[k] u = b • u := by
      have hb₁ : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
      have hb₂ : b⁻¹ * (b * b) = b := by
        rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      change U[k] (z + b⁻¹ • U[k] z) = b • (z + b⁻¹ • U[k] z)
      rw [map_add, map_smul, hodgeRight_sq hd, ← hbSq, smul_smul, hb₂, smul_add,
        smul_smul, hb₁, one_smul, add_comm]
    have hLz : L[k] (U[k] z) = (a * b) • z := by
      rw [hodgeProduct_diagonalLift h, hy, map_smul]
    have huP : L[k] (U[k] u) = (a * b) • u := by
      have hc : L[k] (U[k] (U[k] z)) = U[k] (L[k] (U[k] z)) :=
        (hodgeRight_left_commute (U[k] z)).symm
      change L[k] (U[k] (z + b⁻¹ • U[k] z)) =
        (a * b) • (z + b⁻¹ • U[k] z)
      rw [map_add, map_smul, map_add, map_smul, hc, hLz, map_smul, smul_add,
        smul_smul, smul_smul, mul_comm b⁻¹]
    have huL : L[k] u = a • u := by
      rw [huR, map_smul, mul_comm a b, ← smul_smul] at huP
      have he := congrArg (fun w : V[k] ↦ b⁻¹ • w) huP
      simpa only [smul_smul, inv_mul_cancel_left₀ hb, inv_mul_cancel₀ hb, one_smul] using he
    refine ⟨⟨u, ⟨⟨huI, Module.End.mem_eigenspace_iff.mpr huL⟩,
      Module.End.mem_eigenspace_iff.mpr huR⟩⟩, ?_⟩
    apply Subtype.ext
    funext S
    change b[k].repr u (S, S) = y.val S
    simp only [u, z, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      diagonalLift_coord, coord_hodgeRight hd]
    simp [Ne.symm (compl_middle_ne hd S)]
  exact ⟨LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun _ _ ↦ rfl⟩

local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "π[" k "]" => compactExteriorPowerRepresentation (ι := J) k

private theorem hodgeLeft_commutes {k : ℕ} (h : k + k = Fintype.card J)
    (g : N) (x : V[k]) : L[k] (R[k] g x) = R[k] g (L[k] x) := by
  let p := π[k] g.val.1
  let q := π[k] g.val.2
  have hH : (H[k]).comp p = p.comp H[k] := by
    apply LinearMap.ext
    intro v
    exact orthogonalHodgeOperator_intertwines h g.val.1 v
  have he : (L[k]).comp (R[k] g) = (R[k] g).comp L[k] := by
    change (TensorProduct.map H[k] LinearMap.id).comp (TensorProduct.map p q) =
      (TensorProduct.map p q).comp (TensorProduct.map H[k] LinearMap.id)
    simp only [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, hH]
  exact LinearMap.congr_fun he x

private theorem hodgeRight_commutes {k : ℕ} (h : k + k = Fintype.card J)
    (g : N) (x : V[k]) : U[k] (R[k] g x) = R[k] g (U[k] x) := by
  let p := π[k] g.val.1
  let q := π[k] g.val.2
  have hH : (H[k]).comp q = q.comp H[k] := by
    apply LinearMap.ext
    intro v
    exact orthogonalHodgeOperator_intertwines h g.val.2 v
  have he : (U[k]).comp (R[k] g) = (R[k] g).comp U[k] := by
    change (TensorProduct.map LinearMap.id H[k]).comp (TensorProduct.map p q) =
      (TensorProduct.map p q).comp (TensorProduct.map LinearMap.id H[k])
    simp only [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, hH]
  exact LinearMap.congr_fun he x

/-- The joint Hodge eigenspace, viewed as a representation of the compact split normalizer.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
def typeDMiddleHodgeSubrepresentation (k : ℕ) (h : 2 * k = Fintype.card J) (a b : ℂ) :
    Subrepresentation R[k] where
  toSubmodule := (L[k]).eigenspace a ⊓ (U[k]).eigenspace b
  apply_mem_toSubmodule := by
    have hd : k + k = Fintype.card J := by simpa only [two_mul] using h
    intro g x hx
    obtain ⟨ha, hb⟩ := Submodule.mem_inf.mp hx
    apply Submodule.mem_inf.mpr
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [hodgeLeft_commutes hd, Module.End.mem_eigenspace_iff.mp ha, map_smul]
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [hodgeRight_commutes hd, Module.End.mem_eigenspace_iff.mp hb, map_smul]

local instance typeDMiddleFixedAddCommGroup (k : ℕ)
    (h : 2 * k = Fintype.card J) (a b : ℂ) :
    AddCommGroup ↥(Representation.invariants
      ((typeDMiddleHodgeSubrepresentation (J := J) k h a b).toRepresentation.comp (M).subtype)) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Diagonal coordinates identify the quotient action on the fixed vectors of the joint
Hodge eigenspace with the complement eigenspace of the product eigenvalue.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
noncomputable def typeDMiddleHodgeFixedEquiv [Nonempty J] (k : ℕ)
    (h : 2 * k = Fintype.card J) (a b : ℂ) (hb : b ≠ 0) (hbSq : b * b = (-1 : ℂ)^k) :
    Representation.Equiv (Representation.quotientToInvariants
      (typeDMiddleHodgeSubrepresentation (J := J) k h a b).toRepresentation M)
      ((evenSignedSubsetEigenspace (ι := J) k h (a * b)).toRepresentation.comp
        (typeD_splitWeylEquiv (J := J)).toMonoidHom) := by
  let S := typeDMiddleHodgeSubrepresentation (J := J) k h a b
  let I := Representation.invariants (S.toRepresentation.comp (M).subtype)
  let P := typeDMiddleHodgeFixedSubspace (J := J) k a b
  have hmem (x : S.toSubmodule) :
      x ∈ I ↔ x.val ∈ Representation.invariants ((R[k]).comp (M).subtype) := by
    change (∀ g : ↥M, S.toRepresentation g.val x = x) ↔
      (∀ g : ↥M, R[k] g.val x.val = x.val)
    exact ⟨fun hx g ↦ congrArg Subtype.val (hx g), fun hx g ↦ Subtype.ext (hx g)⟩
  let E : I ≃ₗ[ℂ] P :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨⟨(hmem x.val).mp x.property, x.val.property.1⟩, x.val.property.2⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, ⟨x.property.1.2, x.property.2⟩⟩,
        (hmem _).mpr x.property.1.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let F := (typeDMiddleHodgeFixedEquiv_aux (J := J) k h a b hb hbSq).choose
  have hF (x : P) (T : X[k]) : (F x).val T = b[k].repr x.val (T, T) :=
    (typeDMiddleHodgeFixedEquiv_aux (J := J) k h a b hb hbSq).choose_spec x T
  have he (x : P) : (F x).val = exteriorTensorDiagonal k x.val := funext (hF x)
  let σ := Representation.quotientToInvariants S.toRepresentation M
  let τ := ((evenSignedSubsetEigenspace (ι := J) k h (a * b)).toRepresentation.comp
    (typeD_splitWeylEquiv (J := J)).toMonoidHom)
  have hσ (g : N) (x : I) :
      (E (σ (QuotientGroup.mk g) x)).val = R[k] g x.val.val := rfl
  have hτ (g : N) (y : (middleSubsetComplementOperator (ι := J) k h).eigenspace (a * b)) :
      (τ (QuotientGroup.mk g) y).val = signedSubsetRepresentation k (typeD_splitWeylAction g).val y.val :=
    rfl
  refine Representation.Equiv.mk (E.trans F) ?_
  intro w
  refine Quotient.inductionOn w ?_
  intro g
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (F (E (σ (QuotientGroup.mk g) x))).val =
    (τ (QuotientGroup.mk g) (F (E x))).val
  calc
    _ = exteriorTensorDiagonal k (R[k] g x.val.val) :=
      (he (E (σ (QuotientGroup.mk g) x))).trans (congrArg (exteriorTensorDiagonal k) (hσ g x))
    _ = signedSubsetRepresentation k (typeD_splitWeylAction g).val (exteriorTensorDiagonal k x.val.val) :=
      typeDExteriorTensorDiagonal_map k g x.val.val
    _ = _ :=
      (congrArg (signedSubsetRepresentation k (typeD_splitWeylAction g).val) (he (E x)).symm).trans
        (hτ g (F (E x))).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- In type $D$, each joint Hodge eigenspace satisfying the middle-degree square relations
has irreducible fixed vectors for the compact normalizer quotient.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
theorem typeDMiddleHodgeFixed_irreducible [Nonempty J] (k : ℕ)
    (h : 2 * k = Fintype.card J) (a b : ℂ)
    (haSq : a * a = (-1 : ℂ)^k) (hbSq : b * b = (-1 : ℂ)^k) :
    Representation.IsIrreducible
      (Representation.quotientToInvariants
        (typeDMiddleHodgeSubrepresentation (J := J) k h a b).toRepresentation M) := by
  have ht : (a * b) * (a * b) = 1 := by
    rw [mul_mul_mul_comm, haSq, hbSq, ← mul_pow]
    norm_num
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hbSq
    exact (pow_ne_zero _ (by norm_num)) hbSq.symm
  let w := typeD_splitWeylEquiv (J := J)
  let ρ := (evenSignedSubsetEigenspace (ι := J) k h (a * b)).toRepresentation
  let : Representation.IsIrreducible (ρ.comp w.toMonoidHom) :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective ρ).mpr
      (evenSignedSubsetEigenspace_irreducible k h (a * b) ht)
  exact irreducible_of_representationEquiv (typeDMiddleHodgeFixedEquiv k h a b hb hbSq)

end Langlands.RealCoveringGroups
