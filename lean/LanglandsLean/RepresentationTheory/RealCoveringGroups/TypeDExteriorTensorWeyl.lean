import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # The nonmiddle exterior tensor multiplicities of the equal orthogonal product

The home node is `unitary_shimura.orthogonal_product_exterior_multiplicity`.
-/

noncomputable section

open Matrix Representation Module Set
open scoped TensorProduct BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "O" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "Nsign" => (typeD_splitWeylAction (J := J)).ker
local notation "D" => (evenSignedPermutation (ι := J))
local notation "A" => determinantOneDiagonalSigns J
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])

local instance typeDExteriorTensorModule (k : ℕ) : Module ℂ V[k] := TensorProduct.instModule

local instance typeDExteriorTensorAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The exterior actions in two degrees, tensored and restricted
to the compact split normalizer of the equal orthogonal product.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
def typeDExteriorTensorRepresentationOfDegrees (r s : ℕ) :
    Representation ℂ N (W[r] ⊗[ℂ] W[s]) :=
  Representation.tprod
    ((compactExteriorPowerRepresentation (ι := J) r).comp ((MonoidHom.fst O O).comp (N).subtype))
    ((compactExteriorPowerRepresentation (ι := J) s).comp ((MonoidHom.snd O O).comp (N).subtype))

/-- The exterior tensor action of the equal orthogonal product,
restricted to its compact split normalizer.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
def typeDExteriorTensorRepresentation (k : ℕ) : Representation ℂ N V[k] :=
  typeDExteriorTensorRepresentationOfDegrees k k

private theorem kernel_mem_iff_matching_signs (g : N) :
    g ∈ Nsign ↔ ∃ d : A, g.val =
      (diagonalSignsToSpecialOrthogonal d, diagonalSignsToSpecialOrthogonal d) := by
  have he : g ∈ Nsign ↔
      g ∈ (orthogonalProductSplitWeylAction (Function.Embedding.refl J)).ker := by
    change typeD_splitWeylAction g = 1 ↔ orthogonalProductSplitWeylAction _ g = 1
    exact Subtype.ext_iff
  rw [he, orthogonalProductSplitWeylAction_mem_ker_iff]
  constructor
  · rintro ⟨d, hp, hq⟩
    let M := Matrix.diagonal (fun j ↦ ((d j : ℤ) : ℝ))
    have hp' : g.val.1.val = M := by
      ext i j
      have hh : g.val.1.val i j = if i = j then ((d j : ℤ) : ℝ) else 0 := hp i j
      rw [hh]
      by_cases hij : i = j <;> simp [M, hij]
    have hq' : g.val.2.val = M := by
      ext i j
      rw [hq]
      by_cases hij : i = j <;> simp [M, hij]
    have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.1.property).2
    rw [hp', Matrix.det_diagonal] at hdet
    have hd : ∏ j, d j = 1 := by
      apply Units.ext
      apply Int.cast_injective (α := ℝ)
      simpa only [Units.coe_prod, Int.cast_prod, Units.val_one, Int.cast_one] using hdet
    exact ⟨⟨d, hd⟩, Prod.ext (Subtype.ext hp') (Subtype.ext hq')⟩
  · rintro ⟨d, hd⟩
    refine ⟨d.val, ?_, ?_⟩
    · intro i j
      rw [hd]
      by_cases hij : i = j <;> simp [diagonalSignsToSpecialOrthogonal, hij]
    · intro i j
      rw [hd]
      by_cases hij : i = j <;> simp [diagonalSignsToSpecialOrthogonal, hij]

private def signKernelElement (d : A) : Nsign := by
  let g := diagonalSignsToSpecialOrthogonal d
  have hg (i j : J) : g.val i j = if i = j then ((d.val j : ℤ) : ℝ) else 0 := by
    by_cases hij : i = j <;> simp [g, diagonalSignsToSpecialOrthogonal, hij]
  let n : N := ⟨(g, g), (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr
    ⟨1, d.val, d.val, hg, hg⟩⟩
  exact ⟨n, (kernel_mem_iff_matching_signs n).mpr ⟨d, rfl⟩⟩

private theorem signKernelElement_surjective : Function.Surjective (signKernelElement (J := J)) := by
  intro n
  obtain ⟨d, hd⟩ := (kernel_mem_iff_matching_signs n.val).mp n.property
  exact ⟨d, Subtype.ext (Subtype.ext hd.symm)⟩

theorem typeD_splitWeylKernel_finite : Finite ↥Nsign :=
  Finite.of_surjective signKernelElement signKernelElement_surjective

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- In the equal orthogonal product, two exterior degrees bounded
by half the dimension are equal if the corresponding tensor has
a nonzero vector fixed by the split Weyl kernel.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
theorem typeD_exteriorTensor_degrees_eq_of_nonzero_invariant (r s : ℕ)
    (hr : 2 * r ≤ Fintype.card J) (hs : 2 * s ≤ Fintype.card J)
    (x : W[r] ⊗[ℂ] W[s]) (hx : x ≠ 0)
    (hfix : x ∈ Representation.invariants
      ((typeDExteriorTensorRepresentationOfDegrees (J := J) r s).comp (Nsign).subtype)) :
    r = s := by
  apply exteriorTensor_degrees_eq_of_nonzero_diagonal_sign_fixed r s hr hs x hx
  intro d hd
  let g := diagonalSignsToSpecialOrthogonal (⟨d, hd⟩ : A)
  have hM : g.val.map (algebraMap ℝ ℂ) = Matrix.diagonal (fun j ↦ ((d j : ℤ) : ℂ)) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [g, diagonalSignsToSpecialOrthogonal, Complex.ofReal_intCast]
    · simp [g, diagonalSignsToSpecialOrthogonal, Matrix.diagonal_apply_ne, he]
  rw [Representation.mem_invariants] at hfix
  have h := hfix (signKernelElement ⟨d, hd⟩)
  change TensorProduct.map (exteriorPower.map r (g.val.map (algebraMap ℝ ℂ)).toLin')
    (exteriorPower.map s (g.val.map (algebraMap ℝ ℂ)).toLin') x = x at h
  rwa [hM] at h

local notation "R[" k "]" => typeDExteriorTensorRepresentation (J := J) k
local notation "e[" k "]" => Basis.exteriorPower k (Pi.basisFun ℂ J)
local notation "b[" k "]" => Basis.tensorProduct e[k] e[k]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed tensors in the equal orthogonal product are supported on pairs of equal or
complementary subset indices.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
theorem mem_typeDExteriorTensor_invariants_iff_support (k : ℕ) (x : V[k]) :
    x ∈ Representation.invariants ((R[k]).comp (Nsign).subtype) ↔
      ∀ p : powersetCard J k × powersetCard J k, b[k].repr x p ≠ 0 →
        p.1.val = p.2.val ∨ p.2.val = p.1.valᶜ := by
  have h : x ∈ Representation.invariants ((R[k]).comp (Nsign).subtype) ↔
      x ∈ (compactExteriorTensorSignRepresentation (ι := J) k).invariants := by
    rw [Representation.mem_invariants, Representation.mem_invariants]
    constructor
    · intro hx d
      exact hx (signKernelElement d)
    · intro hx n
      obtain ⟨d, rfl⟩ := signKernelElement_surjective n
      exact hx d
  exact h.trans (mem_compactExteriorTensorSign_invariants_iff x)

set_option backward.isDefEq.respectTransparency false in
private theorem mem_typeDExteriorTensor_invariants_iff (k : ℕ)
    (hmid : 2 * k ≠ Fintype.card J) (x : V[k]) :
    x ∈ Representation.invariants ((R[k]).comp (Nsign).subtype) ↔
      x ∈ exteriorTensorDiagonalSubspace (ι := J) k := by
  rw [mem_typeDExteriorTensor_invariants_iff_support]
  have hdiag := (mem_exteriorTensorDiagonalSubspace_iff_fixed k x).trans
    (exteriorTensor_fixed_all_diagonal_signs_iff k x)
  constructor
  · intro hx
    apply hdiag.mpr
    intro p hp
    rcases hx p hp with he | hc
    · exact Subtype.ext he
    · exact (hmid (card_eq_two_mul_of_exteriorTensor_complement p.1 p.2 hc).symm).elim
  · intro hx p hp
    exact Or.inl (congrArg Subtype.val (hdiag.mp hx p hp))

set_option quotPrecheck false in
local notation "T[" k "]" =>
  (signedSubsetRepresentation (ι := J) k).comp
    ((D).subtype.comp (typeD_splitWeylEquiv (J := J)).toMonoidHom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Diagonal coordinates intertwine the equal orthogonal tensor action with the signed
subset action through the split Weyl homomorphism.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
theorem typeDExteriorTensorDiagonal_map (k : ℕ) (g : N) (x : V[k]) :
    exteriorTensorDiagonal k (R[k] g x) =
      signedSubsetRepresentation k (typeD_splitWeylAction g).val (exteriorTensorDiagonal k x) := by
  let Pmat := (algebraMap ℝ ℂ).mapMatrix g.val.1.val
  let Qmat := (algebraMap ℝ ℂ).mapMatrix g.val.2.val
  let s := orthogonalProductSplitWeylAction (Function.Embedding.refl J) g
  change exteriorTensorDiagonal k
      (TensorProduct.map (exteriorPower.map k Pmat.toLin') (exteriorPower.map k Qmat.toLin') x) =
    signedSubsetRepresentation k s (exteriorTensorDiagonal k x)
  obtain ⟨σ, d, c, hd, hc⟩ :=
    (orthogonalProduct_mem_splitNormalizer_iff (Function.Embedding.refl J) g.val).mp g.property
  have column (C : Matrix J J ℝ) (u : J → ℤˣ)
      (h : ∀ i j, C i j = if i = σ j then ((u j : ℤ) : ℝ) else 0) (j : J) :
      ((algebraMap ℝ ℂ).mapMatrix C).toLin' (Pi.basisFun ℂ J j) =
        ((u j : ℤ) : ℂ) • Pi.basisFun ℂ J (σ j) := by
    funext i
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    change algebraMap ℝ ℂ (C i j) = _
    rw [h]
    by_cases hij : i = σ j <;> simp [hij, Pi.basisFun_apply]
  rw [show s = ⟨fun j ↦ d (σ.symm j) * c (σ.symm j), σ⟩ from
    orthogonalProductSplitWeylAction_eq_of_signedColumns _ g σ d c hd hc]
  exact LinearMap.congr_fun
    (exteriorTensorDiagonal_intertwines_signedPair k σ d c Pmat.toLin' Qmat.toLin'
      (column g.val.1.val d hd) (column g.val.2.val c hc)) x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Away from middle degree, the action on the fixed vectors of the
equal orthogonal exterior tensor is the even signed subset action.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
def typeDExteriorTensorFixedEquiv [Nonempty J] (k : ℕ) (hmid : 2 * k ≠ Fintype.card J) :
    Representation.Equiv (Representation.quotientToInvariants R[k] Nsign) T[k] := by
  let U := exteriorTensorDiagonalSubspace (ι := J) k
  let I := Representation.invariants ((R[k]).comp (Nsign).subtype)
  let e : I ≃ₗ[ℂ] U :=
    { toFun := fun x ↦ ⟨x.val, (mem_typeDExteriorTensor_invariants_iff k hmid x.val).mp x.property⟩
      invFun := fun x ↦ ⟨x.val, (mem_typeDExteriorTensor_invariants_iff k hmid x.val).mpr x.property⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  refine Representation.Equiv.mk (e.trans (exteriorTensorDiagonalFixedEquiv k)) ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply LinearMap.ext
  intro x
  exact typeDExteriorTensorDiagonal_map k g x.val

set_option backward.isDefEq.respectTransparency false in
/-- The spherical multiplicity of the nonmiddle equal-dimensional
orthogonal exterior tensor is the even signed subset representation.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
def typeDExteriorTensorSphericalEquiv [Nonempty J] (k : ℕ) (hmid : 2 * k ≠ Fintype.card J) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation Nsign R[k] (Representation.trivial ℂ N ℂ))
      T[k] := by
  let : Finite ↥Nsign := typeD_splitWeylKernel_finite
  let : Fintype ↥Nsign := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥Nsign : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let f := normalizerSphericalMultiplicityEquivDualInvariants Nsign R[k]
  let j := representationContragredientEquiv (typeDExteriorTensorFixedEquiv k hmid)
  let b := signedSubsetRepresentationSelfDual (ι := J) k
  let ρ := signedSubsetRepresentation (ι := J) k
  let q := (D).subtype.comp (typeD_splitWeylEquiv (J := J)).toMonoidHom
  have h : Representation.Equiv T[k] (Representation.dual T[k]) :=
    Representation.Equiv.mk b.toLinearEquiv (fun w ↦ by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      have he := LinearMap.congr_fun
        (b.toIntertwiningMap.isIntertwining ρ ρ.dual (q w) x) y
      change b (ρ (q w) x) y = b x (ρ (q w)⁻¹ y) at he
      change b (ρ (q w) x) y = b x (ρ (q w⁻¹) y)
      rw [map_inv, he])
  exact f.trans (j.trans h.symm)

/-- Off middle degree the full spherical multiplicity of this exterior
tensor is irreducible for the compact split normalizer quotient.

Blueprint: unitary_shimura.orthogonal_product_exterior_multiplicity
-/
theorem typeDExteriorTensorSpherical_irreducible [Nonempty J] (k : ℕ)
    (hk : k ≤ Fintype.card J) (hmid : 2 * k ≠ Fintype.card J) :
    Representation.IsIrreducible
      (normalizerMultiplicityRepresentation Nsign R[k] (Representation.trivial ℂ N ℂ)) := by
  let w := typeD_splitWeylEquiv (J := J)
  let : Representation.IsIrreducible T[k] := (irreducible_comp_surjective_iff w.toMonoidHom w.surjective
    ((signedSubsetRepresentation (ι := J) k).comp (D).subtype)).mpr
    (signedSubsetRepresentation_even_irreducible k hk hmid)
  exact irreducible_of_representationEquiv (typeDExteriorTensorSphericalEquiv k hmid)

end Langlands.RealCoveringGroups
