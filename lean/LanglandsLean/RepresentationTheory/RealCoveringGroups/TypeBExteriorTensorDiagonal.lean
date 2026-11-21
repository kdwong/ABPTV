import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorAction

/-! # Diagonal exterior tensors in the odd orthogonal product

Home node: unitary_shimura.type_b_exterior_tensor_multiplicity.
-/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "I" => (Unit ⊕ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "z" => (toLex (Sum.inl () : I) : IL)
local notation "X[" k "]" => powersetCard J k
local notation "W[" T "," k "]" => (⋀[ℂ]^k (T → ℂ))
local notation "V[" r "," s "]" => (W[I,r] ⊗[ℂ] W[J,s])
local notation "e[" T "," k "]" => Basis.exteriorPower k (Pi.basisFun ℂ T)
local notation "B[" r "," s "]" => Basis.tensorProduct (e[IL,r]) (e[J,s])
set_option quotPrecheck false in
local notation "e" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer e
local notation "σ" => orthogonalProductSplitWeylAction e
local notation "ρ[" r "," s "]" => typeBExteriorTensorRepresentation (J := J) r s

local instance typeBExteriorDiagonalModule (r s : ℕ) : Module ℂ V[r,s] := TensorProduct.instModule

local instance typeBExteriorDiagonalAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The coefficient function on shared subsets as a diagonal exterior tensor.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBExteriorDiagonalLift (k : ℕ) (additional : Bool) :
    (X[k] → ℂ) →ₗ[ℂ] V[k + additional.toNat,k] :=
  (B[k + additional.toNat,k]).equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun (p : powersetCard IL (k + additional.toNat) × X[k]) ↦
      if p.1 = typeBExteriorIndex additional p.2 then LinearMap.proj p.2 else 0)

theorem typeBExteriorDiagonalLift_coord (k : ℕ) (additional : Bool)
    (f : X[k] → ℂ) (p : powersetCard IL (k + additional.toNat) × X[k]) :
    B[k + additional.toNat,k].repr (typeBExteriorDiagonalLift k additional f) p =
      if p.1 = typeBExteriorIndex additional p.2 then f p.2 else 0 := by
  change (B[k + additional.toNat,k]).equivFun ((B[k + additional.toNat,k]).equivFun.symm
    (LinearMap.pi (fun q : powersetCard IL (k + additional.toNat) × X[k] ↦
      if q.1 = typeBExteriorIndex additional q.2 then LinearMap.proj q.2 else 0) f)) p = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split <;> rfl

theorem typeBExteriorDiagonalLift_basis (k : ℕ) (additional : Bool) (S : X[k]) :
    typeBExteriorDiagonalLift k additional (Pi.basisFun ℂ X[k] S) =
      B[k + additional.toNat,k] (typeBExteriorIndex additional S, S) := by
  apply (B[k + additional.toNat,k]).repr.injective
  apply Finsupp.ext
  rintro ⟨U, T⟩
  simp only [typeBExteriorDiagonalLift_coord, Basis.repr_self, Finsupp.single_apply,
    Pi.basisFun_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h : S = T
  · subst T
    simp [eq_comm]
  · simp [h, Ne.symm h]

private theorem signedSubset_basis (k : ℕ) (w : SignedPermutation J) (S : X[k]) :
    signedSubsetRepresentation k w (Pi.basisFun ℂ X[k] S) =
      subsetSign w.left (subsetPermutation k w.right S).val •
        Pi.basisFun ℂ X[k] (subsetPermutation k w.right S) := by
  let p := subsetPermutation k w.right
  funext U
  change subsetSign w.left U.val * (Pi.basisFun ℂ X[k] S) (p.symm U) =
    subsetSign w.left (p S).val * (Pi.basisFun ℂ X[k] (p S)) U
  rw [Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : U = p S
  · subst U
    simp
  · have hs : p.symm U ≠ S := fun he ↦ h ((p.apply_symm_apply U).symm.trans (congrArg p he))
    simp [h, hs]

private theorem matrix_toLin'_basis_apply {T : Type*} [Fintype T] [DecidableEq T]
    (A : Matrix T T ℂ) (i j : T) : A.toLin' (Pi.basisFun ℂ T j) i = A i j := by
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
private theorem typeBExteriorDiagonalBasis_action (k : ℕ) (additional : Bool)
    (g : N) (S : X[k]) :
    let w := σ g
    let T := subsetPermutation k w.right S
    ρ[k + additional.toNat,k] g (B[k + additional.toNat,k] (typeBExteriorIndex additional S, S)) =
      (if additional then totalCoordinateSign w else 1) • subsetSign w.left T.val •
        B[k + additional.toNat,k] (typeBExteriorIndex additional T, T) := by
  intro w T
  obtain ⟨p, d, c, hd, hc⟩ := (orthogonalProduct_mem_splitNormalizer_iff e g.val).mp g.property
  have hw : w = ⟨fun j ↦ d (p.symm j) * c (p.symm j), p⟩ :=
    orthogonalProductSplitWeylAction_eq_of_signedColumns e g p d c hd hc
  let P : Matrix IL IL ℂ := (algebraMap ℝ ℂ).mapMatrix g.val.1.val
  let Q := (algebraMap ℝ ℂ).mapMatrix g.val.2.val
  let A : Matrix J J ℂ := Matrix.of (fun i j ↦ if i = p j then ((d j : ℤ) : ℂ) else 0)
  have hA (j : J) : A.toLin' (Pi.basisFun ℂ J j) =
      ((d j : ℤ) : ℂ) • Pi.basisFun ℂ J (p j) := by
    funext i
    rw [matrix_toLin'_basis_apply, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hit : i = p j <;> simp [A, hit]
  have hQ (j : J) : Q.toLin' (Pi.basisFun ℂ J j) =
      ((c j : ℤ) : ℂ) • Pi.basisFun ℂ J (p j) := by
    funext i
    rw [matrix_toLin'_basis_apply, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    change algebraMap ℝ ℂ (g.val.2.val i j) = _
    rw [hc]
    by_cases hit : i = p j <;> simp [hit]
  have hP (j : J) : P.toLin' (Pi.basisFun ℂ IL (toLex (Sum.inr j : I))) =
      typeBSharedCoordinateInclusion (A.toLin' (Pi.basisFun ℂ J j)) := by
    rw [hA, map_smul, typeBSharedCoordinateInclusion_basis]
    funext i
    rw [matrix_toLin'_basis_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply]
    change algebraMap ℝ ℂ (g.val.1.val (ofLex i) (e j)) = _
    rw [hd]
    by_cases hit : i = toLex (Sum.inr (p j) : I)
    · subst i
      simp
    · have hneg : ofLex i ≠ (Sum.inr (p j) : I) := fun he ↦ hit (by
        simpa only [toLex_ofLex] using congrArg toLex he)
      simp [hneg, hit]
  have hPz : P.toLin' (Pi.basisFun ℂ IL z) =
      totalCoordinateSign w • Pi.basisFun ℂ IL z := by
    funext i
    rw [matrix_toLin'_basis_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply]
    have hblock := typeB_splitWeylAction_block g
    change g.val.1.val =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Unit ↦ ∏ j, ((w.left j : ℤ) : ℝ))
        0 0 (g.val.2.val * Matrix.diagonal (fun j ↦ ((w.left (w.right j) : ℤ) : ℝ))) at hblock
    change algebraMap ℝ ℂ (g.val.1.val (ofLex i) (Sum.inl ())) = _
    rw [hblock]
    refine Lex.rec (fun u ↦ ?_) i
    cases u with
    | inl u =>
      cases u
      simp [totalCoordinateSign, subsetSign, map_prod]
    | inr j => simp
  let L := TensorProduct.map (typeBExteriorEmbedding (J := J) k additional)
    (LinearMap.id : W[J,k] →ₗ[ℂ] W[J,k])
  have hL (U : X[k]) : L (Basis.tensorProduct (e[J,k]) (e[J,k]) (U, U)) =
      B[k + additional.toNat,k] (typeBExteriorIndex additional U, U) := by
    simp only [L, Basis.tensorProduct_apply', TensorProduct.map_tmul,
      LinearMap.id_apply, typeBExteriorEmbedding_basis]
  let Y := Basis.tensorProduct (e[J,k]) (e[J,k]) (S, S)
  have hY : ρ[k + additional.toNat,k] g (L Y) =
      (if additional then totalCoordinateSign w else 1) • L
        (TensorProduct.map (exteriorPower.map k A.toLin') (exteriorPower.map k Q.toLin') Y) := by
    change TensorProduct.map (exteriorPower.map (k + additional.toNat) P.toLin') (exteriorPower.map k Q.toLin')
      (L Y) = _
    simp only [Y, L, Basis.tensorProduct_apply', TensorProduct.map_tmul, LinearMap.id_apply,
      typeBExteriorEmbedding_intertwines k additional P.toLin' A.toLin'
        (totalCoordinateSign w) hP hPz, ← TensorProduct.smul_tmul']
  have hstep := exteriorTensor_signedPair_diagonal k p d c A.toLin' Q.toLin' hA hQ S
  have hT : T = powersetCard.map k p.toEmbedding S := by
    change subsetPermutation k w.right S = _
    rw [hw]
    rfl
  have hscalar : subsetSign (d * c) S.val = subsetSign w.left T.val := by
    rw [hT, hw]
    change _ = ∏ j ∈ S.val.map p.toEmbedding, (((d (p.symm j) * c (p.symm j) : ℤˣ) : ℤ) : ℂ)
    rw [Finset.prod_map]
    simp [subsetSign, Pi.mul_apply]
  rw [← hL S, hY]
  change (if additional then totalCoordinateSign w else 1) • L
    (TensorProduct.map (exteriorPower.map k A.toLin') (exteriorPower.map k Q.toLin') Y) = _
  rw [show TensorProduct.map (exteriorPower.map k A.toLin') (exteriorPower.map k Q.toLin') Y =
    subsetSign (d * c) S.val • Basis.tensorProduct (e[J,k]) (e[J,k])
      (powersetCard.map k p.toEmbedding S, powersetCard.map k p.toEmbedding S) from hstep,
    map_smul, ← hT, hL, hscalar]

set_option backward.isDefEq.respectTransparency false in
/-- The action on diagonal tensors is the signed subset action, multiplied by
the total coordinate sign when the additional coordinate is inserted.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
theorem typeBExteriorDiagonalLift_intertwines (k : ℕ) (additional : Bool)
    (g : N) (f : X[k] → ℂ) :
    ρ[k + additional.toNat,k] g (typeBExteriorDiagonalLift k additional f) =
      (if additional then totalCoordinateSign (σ g) else 1) •
        typeBExteriorDiagonalLift k additional (signedSubsetRepresentation k (σ g) f) := by
  let L := typeBExteriorDiagonalLift (J := J) k additional
  let w := σ g
  let a := if additional then totalCoordinateSign w else 1
  have h : (ρ[k + additional.toNat,k] g).comp L = a • L.comp (signedSubsetRepresentation k w) := by
    apply (Pi.basisFun ℂ X[k]).ext
    intro S
    change ρ[k + additional.toNat,k] g (L (Pi.basisFun ℂ X[k] S)) =
      a • L (signedSubsetRepresentation k w (Pi.basisFun ℂ X[k] S))
    rw [signedSubset_basis, map_smul]
    change ρ[k + additional.toNat,k] g (typeBExteriorDiagonalLift k additional (Pi.basisFun ℂ X[k] S)) =
      a • subsetSign w.left (subsetPermutation k w.right S).val •
        typeBExteriorDiagonalLift k additional (Pi.basisFun ℂ X[k] (subsetPermutation k w.right S))
    rw [typeBExteriorDiagonalLift_basis, typeBExteriorDiagonalLift_basis]
    exact typeBExteriorDiagonalBasis_action k additional g S
  exact LinearMap.congr_fun h f

end Langlands.RealCoveringGroups
