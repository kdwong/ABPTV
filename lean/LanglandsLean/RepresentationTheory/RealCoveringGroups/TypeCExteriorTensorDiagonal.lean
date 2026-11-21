import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids

/-! # The diagonal exterior tensor action in type C

Home node: unitary_shimura.type_c_exterior_tensor_diagonal.
-/

noncomputable section

open Matrix Module Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "e[" j "]" => Basis.exteriorPower j (Pi.basisFun ℂ ι)
local notation "b[" j "]" => Basis.tensorProduct e[j] e[j]

private theorem diagonalCoefficient_basis (k : ℕ) (S T R : powersetCard ι k) :
    exteriorTensorDiagonal k (b[k] (S, T)) R = if (S, T) = (R, R) then 1 else 0 := by
  simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_apply]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking diagonal coordinates intertwines the square of the exterior
action of a monomial map with the signed subset action when the squared
column scalars are the signs on the target coordinates.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
theorem exteriorTensorDiagonal_intertwines_signedSubset
    (k : ℕ) (g : SignedPermutation ι) (d : ι → ℂ) (A : Module.End ℂ (ι → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ ι i) = d i • Pi.basisFun ℂ ι (g.right i))
    (hd : ∀ i, d i * d i = ((g.left (g.right i) : ℤ) : ℂ)) :
    (exteriorTensorDiagonal k).comp
      (TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k A)) =
      (signedSubsetRepresentation k g).comp (exteriorTensorDiagonal k) := by
  classical
  let P := subsetPermutation k g.right
  let c (S : powersetCard ι k) := ∏ i ∈ S.val, d i
  have hc (S : powersetCard ι k) : c S * c S = subsetSign g.left (P S).val := by
    change (∏ i ∈ S.val, d i) * (∏ i ∈ S.val, d i) =
      ∏ i ∈ S.val.map g.right.toEmbedding, ((g.left i : ℤ) : ℂ)
    rw [← Finset.prod_mul_distrib, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ hd i
  apply (b[k]).ext
  rintro ⟨S, T⟩
  funext R
  change exteriorTensorDiagonal k
      (TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k A) (b[k] (S, T))) R =
    subsetSign g.left R.val * exteriorTensorDiagonal k (b[k] (S, T)) (P.symm R)
  obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis k g.right d A hA S
  obtain ⟨η, hη⟩ := exteriorPower_monomial_basis k g.right d A hA T
  change exteriorPower.map k A (e[k] S) = (c S * ((ε : ℤ) : ℂ)) • e[k] (P S) at hε
  change exteriorPower.map k A (e[k] T) = (c T * ((η : ℤ) : ℂ)) • e[k] (P T) at hη
  have hm (U V : powersetCard ι k) : (P U, P V) = (R, R) ↔
      (U, V) = (P.symm R, P.symm R) := by
    simp only [Prod.mk.injEq, Equiv.eq_symm_apply]
  by_cases hST : S = T
  · subst T
    have hsq : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> norm_num [h]
    have hcs : (c S * ((ε : ℤ) : ℂ)) * (c S * ((ε : ℤ) : ℂ)) =
        subsetSign g.left (P S).val := by
      rw [mul_mul_mul_comm, hsq, mul_one, hc]
    have hdiag : TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k A) (b[k] (S, S)) =
        subsetSign g.left (P S).val • b[k] (P S, P S) := by
      simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, hε,
        TensorProduct.smul_tmul_smul, hcs]
    rw [hdiag]
    change exteriorTensorDiagonal k (subsetSign g.left (P S).val • b[k] (P S, P S)) R =
      subsetSign g.left R.val * exteriorTensorDiagonal k (b[k] (S, S)) (P.symm R)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, diagonalCoefficient_basis,
      diagonalCoefficient_basis]
    by_cases h : (P S, P S) = (R, R)
    · have hR : P S = R := congrArg Prod.fst h
      rw [if_pos h, if_pos ((hm S S).mp h), hR]
    · rw [if_neg h, if_neg (mt (hm S S).mpr h), mul_zero, mul_zero]
  · have hne : (P S, P T) ≠ (R, R) := fun h ↦
      hST (P.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
    have hoff : TensorProduct.map (exteriorPower.map k A) (exteriorPower.map k A) (b[k] (S, T)) =
        ((c S * ((ε : ℤ) : ℂ)) * (c T * ((η : ℤ) : ℂ))) • b[k] (P S, P T) := by
      simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, hε, hη,
        TensorProduct.smul_tmul_smul]
    rw [hoff]
    rw [map_smul, Pi.smul_apply, diagonalCoefficient_basis, diagonalCoefficient_basis,
      if_neg hne, if_neg (mt (hm S T).mpr hne), smul_zero, mul_zero]


/-- The subspace of exterior tensor squares supported on pairs of equal
exterior basis indices.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
def exteriorTensorDiagonalSubspace (k : ℕ) : Submodule ℂ V[k] :=
  ⨅ p : {p : powersetCard ι k × powersetCard ι k // p.1 ≠ p.2},
    LinearMap.ker (b[k].coord p.val)


/-- The diagonal exterior tensor subspace is the fixed subspace for the
action of all independent coordinate signs.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
theorem mem_exteriorTensorDiagonalSubspace_iff_fixed (k : ℕ) (x : V[k]) :
    x ∈ exteriorTensorDiagonalSubspace k ↔
      ∀ d : ι → ℤˣ,
        let A := exteriorPower.map k (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
        TensorProduct.map A A x = x := by
  classical
  rw [exteriorTensor_fixed_all_diagonal_signs_iff]
  simp only [exteriorTensorDiagonalSubspace, Submodule.mem_iInf, LinearMap.mem_ker,
    Basis.coord_apply, Subtype.forall]
  constructor
  · intro h p hn
    by_contra he
    exact hn (h p he)
  · intro h p he
    by_contra hn
    exact he (h p hn)

/-- The diagonal coordinate map is a linear isomorphism on the fixed
subspace of the independent coordinate signs.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
def exteriorTensorDiagonalFixedEquiv (k : ℕ) :
    exteriorTensorDiagonalSubspace (ι := ι) k ≃ₗ[ℂ] (powersetCard ι k → ℂ) := by
  classical
  let U := exteriorTensorDiagonalSubspace (ι := ι) k
  let : Module ℂ U := U.module
  let : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℂ
  let f := (exteriorTensorDiagonal k).comp U.subtype
  have hU (x : V[k]) := (mem_exteriorTensorDiagonalSubspace_iff_fixed k x).trans
    (exteriorTensor_fixed_all_diagonal_signs_iff k x)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · refine (LinearMap.ker_eq_bot (f := f)).mp ?_
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    apply b[k].repr.injective
    apply Finsupp.ext
    rintro ⟨S, T⟩
    by_cases h : S = T
    · subst T
      exact congrFun (LinearMap.mem_ker.mp hx) S
    · change b[k].repr x.val (S, T) = b[k].repr (0 : V[k]) (S, T)
      rw [map_zero, Finsupp.zero_apply]
      by_contra hn
      exact h ((hU x.val).mp x.property (S, T) hn)
  · intro z
    let F : powersetCard ι k × powersetCard ι k → ℂ :=
      fun p ↦ if p.1 = p.2 then z p.1 else 0
    let x := b[k].equivFun.symm F
    have hx (p : powersetCard ι k × powersetCard ι k) : b[k].repr x p = F p :=
      congrFun (b[k].equivFun.apply_symm_apply F) p
    refine ⟨⟨x, (hU x).mpr (fun p hn ↦ ?_)⟩, ?_⟩
    · by_contra h
      exact hn ((hx p).trans (if_neg h))
    · funext S
      change b[k].repr x (S, S) = z S
      rw [hx, show F (S, S) = z S from if_pos rfl]

local notation "KC" => (symplecticOrthogonalSubgroup ι : Type _)

/-- The Cartan-fixed vectors of the actual compact symplectic tensor action
are precisely the diagonal exterior tensors.

Blueprint: unitary_shimura.type_c_exterior_tensor_diagonal
-/
theorem symplecticCompactExteriorTensor_fixed_diagonal_iff (k : ℕ) (x : V[k]) :
    (∀ g : KC, g.val.val.IsDiag → symplecticCompactExteriorTensorRepresentation k g x = x) ↔
      x ∈ exteriorTensorDiagonalSubspace k := by
  rw [mem_exteriorTensorDiagonalSubspace_iff_fixed]
  constructor
  · intro h d
    have hd : diagonal (fun i ↦ ((d i : ℤ) : ℂ)) ∈
        (symplecticOrthogonalComplexMatrix (ι := ι)) '' {g : KC | g.val.val.IsDiag} := by
      rw [symplecticOrthogonalComplexMatrix_diagonal_range]
      exact ⟨d, rfl⟩
    obtain ⟨g, hg, hgd⟩ := hd
    have hx := h g hg
    change TensorProduct.map
      (exteriorPower.map k (symplecticOrthogonalComplexMatrix g).toLin')
      (exteriorPower.map k (symplecticOrthogonalComplexMatrix g).toLin') x = x at hx
    rw [hgd] at hx
    exact hx
  · intro h g hg
    have hd : symplecticOrthogonalComplexMatrix g ∈
        Set.range (fun d : ι → ℤˣ ↦ diagonal (fun i ↦ ((d i : ℤ) : ℂ))) := by
      rw [← symplecticOrthogonalComplexMatrix_diagonal_range]
      exact ⟨g, hg, rfl⟩
    obtain ⟨d, hd⟩ := hd
    change TensorProduct.map
      (exteriorPower.map k (symplecticOrthogonalComplexMatrix g).toLin')
      (exteriorPower.map k (symplecticOrthogonalComplexMatrix g).toLin') x = x
    rw [← hd]
    exact h d

end Langlands.RealCoveringGroups
