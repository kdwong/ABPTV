import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorDegrees
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Sum.Order

/-! # Cartan fixed vectors in the odd orthogonal exterior tensor

Home node: unitary_shimura.type_b_exterior_degrees.
-/

noncomputable section

open Matrix Representation Module Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "I" => (Unit ⊕ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "O[" X "]" => (Matrix.specialOrthogonalGroup X ℝ : Type _)

private def sharedCoordinateEmbedding (J : Type*) : J ↪ Unit ⊕ J :=
  ⟨Sum.inr, Sum.inr_injective⟩

local notation "e" => sharedCoordinateEmbedding J
local notation "N" => orthogonalProductSplitNormalizer e
set_option quotPrecheck false in
local notation "M" => (orthogonalProductSplitWeylAction e).ker
local notation "D" => determinantOneDiagonalSigns J
local notation "W[" X "," r "]" => (⋀[ℂ]^r (X → ℂ))
local notation "V[" r "," s "]" => (W[I,r] ⊗[ℂ] W[J,s])
local notation "B[" r "," s "]" => Basis.tensorProduct
  (Basis.exteriorPower r (Pi.basisFun ℂ IL)) (Basis.exteriorPower s (Pi.basisFun ℂ J))

local instance typeBExteriorTensorModule (r s : ℕ) : Module ℂ V[r,s] := TensorProduct.instModule

local instance typeBExteriorTensorAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- The exterior tensor representation of the compact split normalizer
of the odd orthogonal product.

Blueprint: unitary_shimura.type_b_exterior_degrees
-/
def typeBExteriorTensorRepresentation (r s : ℕ) : Representation ℂ N V[r,s] :=
  Representation.tprod
    ((compactExteriorPowerRepresentation (ι := I) r).comp
      ((MonoidHom.fst O[I] O[J]).comp (N).subtype))
    ((compactExteriorPowerRepresentation (ι := J) s).comp
      ((MonoidHom.snd O[I] O[J]).comp (N).subtype))

local notation "ρ[" r "," s "]" => typeBExteriorTensorRepresentation (J := J) r s

private def extendedSigns (d : J → ℤˣ) : I → ℤˣ := Sum.elim (fun _ ↦ 1) d

private def determinantOneExtendedSigns (d : D) : determinantOneDiagonalSigns I :=
  ⟨extendedSigns d.val, by
    change ∏ i : I, extendedSigns d.val i = 1
    have hd : ∏ j, d.val j = 1 := d.property
    rw [Fintype.prod_sum_type]
    simp [extendedSigns, hd]⟩

private theorem extendedSigns_prod_subset (d : J → ℤˣ) (S : Finset IL) :
    ∏ i ∈ S, extendedSigns d (ofLex i) = ∏ j ∈ Finset.univ.filter (fun j ↦
      toLex (Sum.inr j : I) ∈ S), d j := by
  classical
  calc
    _ = ∏ i : IL, if i ∈ S then extendedSigns d (ofLex i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ i : I, if toLex i ∈ S then extendedSigns d i else 1 := by
      simpa only [ofLex_toLex] using
        ((toLex : I ≃ IL).prod_comp (fun i ↦ if i ∈ S then extendedSigns d (ofLex i) else 1)).symm
    _ = _ := by
      rw [Fintype.prod_sum_type, Finset.prod_filter]
      simp [extendedSigns]

private theorem typeB_kernel_matching_signs (g : N) :
    g ∈ M ↔ ∃ d : D, g.val =
      (diagonalSignsToSpecialOrthogonal (determinantOneExtendedSigns d),
        diagonalSignsToSpecialOrthogonal d) := by
  classical
  constructor
  · intro hg
    obtain ⟨d, _, hc⟩ := (orthogonalProductSplitWeylAction_mem_ker_iff e g).mp hg
    let Q := Matrix.diagonal (fun j ↦ ((d j : ℤ) : ℝ))
    have hQ : g.val.2.val = Q := by
      ext i j
      have he := hc i j
      change g.val.2.val i j = if i = j then ((d j : ℤ) : ℝ) else 0 at he
      rw [he]
      by_cases hij : i = j <;> simp [Q, hij]
    have hP : g.val.1.val = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 Q := by
      rw [← hQ]
      exact typeB_splitWeylAction_kernel_block g hg
    have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp g.val.2.property).2
    rw [hQ, Matrix.det_diagonal] at hdet
    have hd : ∏ j, d j = 1 := by
      apply Units.ext
      apply Int.cast_injective (α := ℝ)
      simpa only [Units.coe_prod, Int.cast_prod, Units.val_one, Int.cast_one] using hdet
    refine ⟨⟨d, hd⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext hQ)⟩
    rw [hP]
    ext (i | i) (j | j)
    · cases i
      cases j
      simp [determinantOneExtendedSigns, diagonalSignsToSpecialOrthogonal, extendedSigns]
    · simp [determinantOneExtendedSigns, diagonalSignsToSpecialOrthogonal, extendedSigns]
    · simp [determinantOneExtendedSigns, diagonalSignsToSpecialOrthogonal, extendedSigns]
    · by_cases hij : i = j <;>
        simp [determinantOneExtendedSigns, diagonalSignsToSpecialOrthogonal, extendedSigns, Q, hij]
  · rintro ⟨d, hd⟩
    apply (orthogonalProductSplitWeylAction_mem_ker_iff e g).mpr
    refine ⟨d.val, ?_, ?_⟩
    · intro i j
      change g.val.1.val i (Sum.inr j) = if i = Sum.inr j then ((d.val j : ℤ) : ℝ) else 0
      rw [hd]
      by_cases hij : i = Sum.inr j <;>
        simp [determinantOneExtendedSigns, diagonalSignsToSpecialOrthogonal, extendedSigns, hij]
    · intro i j
      rw [hd]
      by_cases hij : i = j <;> simp [diagonalSignsToSpecialOrthogonal, hij]

private def typeB_signKernelElement (d : D) : M := by
  let P := diagonalSignsToSpecialOrthogonal (determinantOneExtendedSigns d)
  let Q := diagonalSignsToSpecialOrthogonal d
  have hP (i : I) (j : J) :
      P.val i (e j) = if i = e j then ((d.val j : ℤ) : ℝ) else 0 := by
    change P.val i (Sum.inr j) = _
    by_cases hij : i = Sum.inr j <;>
      simp [P, sharedCoordinateEmbedding, determinantOneExtendedSigns,
        diagonalSignsToSpecialOrthogonal, extendedSigns, hij]
  have hQ (i j : J) : Q.val i j = if i = j then ((d.val j : ℤ) : ℝ) else 0 := by
    by_cases hij : i = j <;> simp [Q, diagonalSignsToSpecialOrthogonal, hij]
  let n : N := ⟨(P, Q), (orthogonalProduct_mem_splitNormalizer_iff _ _).mpr
    ⟨1, d.val, d.val, hP, hQ⟩⟩
  exact ⟨n, (typeB_kernel_matching_signs n).mpr ⟨d, rfl⟩⟩

private theorem typeB_signKernelElement_surjective :
    Function.Surjective (typeB_signKernelElement (J := J)) := by
  intro z
  obtain ⟨d, hd⟩ := (typeB_kernel_matching_signs z.val).mp z.property
  exact ⟨d, Subtype.ext (Subtype.ext hd.symm)⟩

theorem typeB_splitWeylKernel_finite : Finite ↥M :=
  Finite.of_surjective typeB_signKernelElement typeB_signKernelElement_surjective

private def complexSign : ℤˣ →* ℂ where
  toFun d := ((d : ℤ) : ℂ)
  map_one' := by norm_num
  map_mul' d c := by simp

private theorem complexSign_eq_one (d : ℤˣ) : complexSign d = 1 ↔ d = 1 := by
  rcases Int.units_eq_one_or d with rfl | rfl <;> norm_num [complexSign]

set_option backward.isDefEq.respectTransparency false in
private theorem typeB_signKernel_on_basis (r s : ℕ) (d : D)
    (p : powersetCard IL r × powersetCard J s) :
    ρ[r,s] (typeB_signKernelElement d).val (B[r,s] p) =
      complexSign ((∏ j ∈ Finset.univ.filter (fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val), d.val j)
        * (∏ j ∈ p.2.val, d.val j)) • B[r,s] p := by
  let P := Matrix.diagonal (fun i : I ↦ ((extendedSigns d.val i : ℤ) : ℂ))
  let Q := Matrix.diagonal (fun j : J ↦ ((d.val j : ℤ) : ℂ))
  have hP : (algebraMap ℝ ℂ).mapMatrix
    (diagonalSignsToSpecialOrthogonal (determinantOneExtendedSigns d)).val = P := by
    ext i j
    by_cases hij : i = j <;> simp [P, determinantOneExtendedSigns,
      diagonalSignsToSpecialOrthogonal, hij]
  have hQ : (algebraMap ℝ ℂ).mapMatrix (diagonalSignsToSpecialOrthogonal d).val = Q := by
    ext i j
    by_cases hij : i = j <;> simp [Q, diagonalSignsToSpecialOrthogonal, hij]
  change TensorProduct.map
    (exteriorPower.map r ((algebraMap ℝ ℂ).mapMatrix
      (diagonalSignsToSpecialOrthogonal (determinantOneExtendedSigns d)).val).toLin')
    (exteriorPower.map s ((algebraMap ℝ ℂ).mapMatrix
      (diagonalSignsToSpecialOrthogonal d).val).toLin') (B[r,s] p) = _
  rw [hP, hQ]
  change TensorProduct.map (exteriorPower.map r
      (Matrix.diagonal (fun i : IL ↦ ((extendedSigns d.val (ofLex i) : ℤ) : ℂ))).toLin')
      (exteriorPower.map s Q.toLin') (B[r,s] p) = _
  simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, exteriorPower_diagonal_basis,
    Q, TensorProduct.smul_tmul_smul]
  have hc : (∏ i ∈ p.1.val, complexSign (extendedSigns d.val (ofLex i))) *
      (∏ j ∈ p.2.val, complexSign (d.val j)) =
      complexSign ((∏ j ∈ Finset.univ.filter (fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val), d.val j) *
        (∏ j ∈ p.2.val, d.val j)) := by
    rw [← map_prod, ← map_prod, ← map_mul, extendedSigns_prod_subset]
  change ((∏ i ∈ p.1.val, complexSign (extendedSigns d.val (ofLex i))) *
    (∏ j ∈ p.2.val, complexSign (d.val j))) • _ = _
  rw [hc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- Fixed vectors of the split Weyl kernel have exterior tensor support exactly on
the pairs for which the shared part of the first subset equals the second
subset or its complement.

Blueprint: unitary_shimura.type_b_exterior_degrees
-/
theorem mem_typeBExteriorTensor_invariants_iff (r s : ℕ) (x : V[r,s]) :
    x ∈ Representation.invariants ((ρ[r,s]).comp (M).subtype) ↔
    ∀ p : powersetCard IL r × powersetCard J s, (B[r,s]).repr x p ≠ 0 →
      let R := Finset.univ.filter fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val
      R = p.2.val ∨ p.2.val = Rᶜ := by
  classical
  let χ (d : D) (p : powersetCard IL r × powersetCard J s) :=
    (∏ j ∈ Finset.univ.filter (fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val), d.val j)
      * (∏ j ∈ p.2.val, d.val j)
  have hcoord (d : D) (p : powersetCard IL r × powersetCard J s) :
      (B[r,s]).repr (ρ[r,s] (typeB_signKernelElement d).val x) p =
        complexSign (χ d p) * (B[r,s]).repr x p :=
    coord_diagonal_apply B[r,s] _ _ (typeB_signKernel_on_basis r s d) x p
  rw [Representation.mem_invariants]
  constructor
  · intro hx p hp
    apply (prod_even_signs_mul_prod_eq_one_iff _ _).mp
    intro d hd
    let z : D := ⟨d, hd⟩
    have he := hcoord z p
    have hz := hx (typeB_signKernelElement z)
    change ρ[r,s] (typeB_signKernelElement z).val x = x at hz
    rw [hz] at he
    exact (complexSign_eq_one _).mp
      (mul_right_cancel₀ hp (he.symm.trans (one_mul _).symm))
  · intro hx z
    obtain ⟨d, rfl⟩ := typeB_signKernelElement_surjective z
    apply (B[r,s]).repr.injective
    apply Finsupp.ext
    intro p
    change (B[r,s]).repr (ρ[r,s] (typeB_signKernelElement d).val x) p = _
    rw [hcoord]
    by_cases hp : (B[r,s]).repr x p = 0
    · rw [hp, mul_zero]
    · have hχ : χ d p = 1 :=
        (prod_even_signs_mul_prod_eq_one_iff _ _).mpr (hx p hp) d.val d.property
      rw [(complexSign_eq_one _).mpr hχ, one_mul]

private def lexSumOptionEquiv : IL ≃ Option J where
  toFun x := Sum.elim (fun _ ↦ none) some (ofLex x)
  invFun x := toLex (x.elim (Sum.inl ()) Sum.inr : I)
  left_inv x := by
    refine Lex.rec (fun i ↦ ?_) x
    rcases i with ⟨⟩ | i <;> rfl
  right_inv x := by cases x <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- In the bounded exterior degrees, a nonzero fixed coordinate with
complementary shared subsets occurs only in the two maximal degrees.
For equal shared subsets, the first degree exceeds the second precisely
when the additional coordinate is present.

Blueprint: unitary_shimura.type_b_exterior_degrees
-/
theorem typeB_exteriorTensor_support_of_bounded_degrees (r s : ℕ)
    (hr : 2 * r ≤ Fintype.card J + 1) (hs : 2 * s ≤ Fintype.card J)
    (x : V[r,s]) (hx : x ∈ Representation.invariants ((ρ[r,s]).comp (M).subtype))
    (p : powersetCard IL r × powersetCard J s) (hp : (B[r,s]).repr x p ≠ 0) :
    let R := Finset.univ.filter fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val
    (R = p.2.val ∧ r = s + if toLex (Sum.inl () : I) ∈ p.1.val then 1 else 0) ∨
      (p.2.val = Rᶜ ∧ toLex (Sum.inl () : I) ∉ p.1.val ∧
        r = (Fintype.card J + 1) / 2 ∧ s = Fintype.card J / 2) := by
  classical
  let f : IL ≃ Option J := lexSumOptionEquiv
  let S := p.1.val.map f.toEmbedding
  let T := p.2.val
  let R := Finset.univ.filter fun j ↦ toLex (Sum.inr j : I) ∈ p.1.val
  have hS : S.card = r := (Finset.card_map f.toEmbedding).trans p.1.property
  have hT : T.card = s := p.2.property
  have hshared (j : J) : some j ∈ S ↔ toLex (Sum.inr j : I) ∈ p.1.val := by
    rw [Finset.mem_map_equiv]
    rfl
  have hnone : none ∈ S ↔ toLex (Sum.inl () : I) ∈ p.1.val := by
    rw [Finset.mem_map_equiv]
    rfl
  have hR : (Finset.univ.filter fun j ↦ some j ∈ S) = R := by
    ext j
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, hshared]
  have hsign : ∀ d : J → ℤˣ, (∏ j, d j) = 1 →
      (∏ j ∈ (Finset.univ.filter fun j ↦ some j ∈ S), d j) * (∏ j ∈ T, d j) = 1 := by
    rw [hR]
    exact (prod_even_signs_mul_prod_eq_one_iff _ _).mpr
      ((mem_typeBExteriorTensor_invariants_iff r s x).mp hx p hp)
  have he := typeB_exteriorDegrees_of_trivial_sign_character S T
    (by simpa only [hS] using hr) (by simpa only [hT] using hs) hsign
  simpa only [hR, hS, hT, hnone, T] using he

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero split-kernel invariant in bounded exterior degrees of
the odd orthogonal product forces the positive exterior degree to
equal the negative degree or exceed it by one.

Blueprint: unitary_shimura.type_b_exterior_degrees
-/
theorem typeB_exteriorTensor_degrees_of_nonzero_invariant (r s : ℕ)
    (hr : 2 * r ≤ Fintype.card J + 1) (hs : 2 * s ≤ Fintype.card J)
    (x : V[r,s]) (hx : x ≠ 0)
    (hfix : x ∈ Representation.invariants ((ρ[r,s]).comp (M).subtype)) :
    r = s ∨ r = s + 1 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, (B[r,s]).repr x p ≠ 0 := by
    by_contra! h
    apply hx
    apply (B[r,s]).repr.injective
    ext p
    simpa using h p
  rcases typeB_exteriorTensor_support_of_bounded_degrees r s hr hs x hfix p hp with
    ⟨_, he⟩ | ⟨_, _, h₁, h₂⟩
  · split at he
    · exact Or.inr he
    · exact Or.inl (by simpa only [Nat.add_zero] using he)
  · omega

end Langlands.RealCoveringGroups
