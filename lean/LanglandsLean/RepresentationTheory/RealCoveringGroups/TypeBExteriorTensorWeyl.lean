import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorDiagonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl

/-! # Spherical exterior tensor multiplicities in type B outside the joint maximal degrees

Home node: unitary_shimura.type_b_exterior_tensor_multiplicity.
-/

noncomputable section

open Matrix Module Representation Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "I" => (Unit ⊕ J)
local notation "IL" => (Unit ⊕ₗ J)
local notation "z" => (toLex (Sum.inl () : I) : IL)
local notation "X[" k "]" => powersetCard J k
local notation "W[" T "," k "]" => (⋀[ℂ]^k (T → ℂ))
local notation "V[" r "," s "]" => (W[I,r] ⊗[ℂ] W[J,s])
local notation "B[" r "," s "]" => Basis.tensorProduct
  (Basis.exteriorPower r (Pi.basisFun ℂ IL)) (Basis.exteriorPower s (Pi.basisFun ℂ J))
set_option quotPrecheck false in
local notation "e" => (⟨Sum.inr, Sum.inr_injective⟩ : J ↪ I)
local notation "N" => orthogonalProductSplitNormalizer e
local notation "σ" => orthogonalProductSplitWeylAction e
set_option quotPrecheck false in
local notation "M" => (σ).ker
local notation "ρ[" r "," s "]" => typeBExteriorTensorRepresentation (J := J) r s
set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp
  (typeB_splitWeylEquiv (J := J)).toMonoidHom

local instance typeBExteriorWeylModule (r s : ℕ) : Module ℂ V[r,s] := TensorProduct.instModule

local instance typeBExteriorWeylAddCommGroup (r s : ℕ) : AddCommGroup V[r,s] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem typeBExteriorTensor_invariants_support_diagonal (k : ℕ) (additional : Bool)
    (hr : 2 * (k + additional.toNat) ≤ Fintype.card J + 1) (hs : 2 * k ≤ Fintype.card J)
    (hn : ¬(k + additional.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2))
    (x : V[k + additional.toNat,k])
    (hx : x ∈ Representation.invariants ((ρ[k + additional.toNat,k]).comp (M).subtype)) :
      ∀ p : powersetCard IL (k + additional.toNat) × X[k],
        B[k + additional.toNat,k].repr x p ≠ 0 → p.1 = typeBExteriorIndex additional p.2 := by
  classical
  intro p hp
  rcases typeB_exteriorTensor_support_of_bounded_degrees _ k hr hs x hx p hp with h | h
  · obtain ⟨hS, hdegree⟩ := h
    have hz : z ∈ p.1.val ↔ additional = true := by
      cases additional with
      | false =>
        simp only [Bool.false_eq_true, iff_false]
        intro hy
        rw [if_pos hy] at hdegree
        change k + 0 = k + 1 at hdegree
        omega
      | true =>
        simp only [iff_true]
        by_contra hy
        rw [if_neg hy, add_zero] at hdegree
        change k + 1 = k at hdegree
        omega
    apply Subtype.ext
    ext i
    refine Lex.rec (fun j ↦ ?_) i
    cases j with
    | inl u =>
      cases u
      exact hz.trans (mem_typeBExteriorIndex_additional additional p.2).symm
    | inr j =>
      have hj := congrArg (fun S : Finset J ↦ j ∈ S) hS
      have he : toLex (Sum.inr j : I) ∈ p.1.val ↔ j ∈ p.2.val := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using iff_of_eq hj
      exact he.trans (mem_typeBExteriorIndex_shared additional p.2 j).symm
  · exact (hn ⟨h.2.2.1, h.2.2.2⟩).elim

set_option backward.isDefEq.respectTransparency false in
theorem typeBExteriorDiagonalLift_mem_invariants (k : ℕ) (additional : Bool) (f : X[k] → ℂ) :
    typeBExteriorDiagonalLift k additional f ∈
      Representation.invariants ((ρ[k + additional.toNat,k]).comp (M).subtype) := by
  apply (mem_typeBExteriorTensor_invariants_iff _ k _).mpr
  intro p hp
  have he : p.1 = typeBExteriorIndex additional p.2 := by
    by_contra hn
    exact hp ((typeBExteriorDiagonalLift_coord k additional f p).trans (if_neg hn))
  left
  rw [he]
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_typeBExteriorIndex_shared additional p.2 j

/-- Projection onto the coefficients of the diagonal exterior tensors.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBExteriorDiagonalProjection (k : ℕ) (additional : Bool) :
    V[k + additional.toNat,k] →ₗ[ℂ] (X[k] → ℂ) :=
  LinearMap.pi (fun S ↦ (B[k + additional.toNat,k]).coord (typeBExteriorIndex additional S, S))

theorem typeBExteriorDiagonalProjection_lift (k : ℕ) (additional : Bool) (f : X[k] → ℂ) :
    typeBExteriorDiagonalProjection k additional (typeBExteriorDiagonalLift k additional f) = f := by
  funext S
  change B[k + additional.toNat,k].repr (typeBExteriorDiagonalLift k additional f)
    (typeBExteriorIndex additional S, S) = f S
  rw [typeBExteriorDiagonalLift_coord, if_pos rfl]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private def typeBExteriorDiagonalLiftEquiv (k : ℕ) (additional : Bool)
    (hr : 2 * (k + additional.toNat) ≤ Fintype.card J + 1) (hs : 2 * k ≤ Fintype.card J)
    (hn : ¬(k + additional.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2)) :
    (X[k] → ℂ) ≃ₗ[ℂ] Representation.invariants ((ρ[k + additional.toNat,k]).comp (M).subtype) := by
  let L := typeBExteriorDiagonalLift (J := J) k additional
  let P := typeBExteriorDiagonalProjection (J := J) k additional
  refine
    { toFun := fun f ↦ ⟨L f, typeBExteriorDiagonalLift_mem_invariants k additional f⟩
      invFun := fun x ↦ P x.val
      left_inv := typeBExteriorDiagonalProjection_lift k additional
      right_inv := ?_
      map_add' := fun x y ↦ Subtype.ext (map_add L x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul L c x) }
  · intro x
    apply Subtype.ext
    apply (B[k + additional.toNat,k]).repr.injective
    apply Finsupp.ext
    intro p
    change B[k + additional.toNat,k].repr (L (P x.val)) p = B[k + additional.toNat,k].repr x.val p
    rw [typeBExteriorDiagonalLift_coord]
    by_cases hp : p.1 = typeBExteriorIndex additional p.2
    · rw [if_pos hp]
      change B[k + additional.toNat,k].repr x.val (typeBExteriorIndex additional p.2, p.2) = _
      exact congrArg (B[k + additional.toNat,k].repr x.val) (Prod.ext hp.symm rfl)
    · rw [if_neg hp]
      exact (not_not.mp (mt
        (typeBExteriorTensor_invariants_support_diagonal k additional hr hs hn x.val x.property p)
        hp)).symm

omit [LinearOrder J] in
theorem exists_typeBExteriorSubsetEquiv (k l : ℕ) (additional : Bool)
    (hl : if additional then k + l = Fintype.card J else l = k) :
    ∃ E : (X[k] → ℂ) ≃ₗ[ℂ] (X[l] → ℂ),
      ∀ (w : SignedPermutation J) (f : X[k] → ℂ),
        E ((if additional then totalCoordinateSign w else 1) • signedSubsetRepresentation k w f) =
          signedSubsetRepresentation l w (E f) := by
  cases additional with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hl ⊢
    subst l
    exact ⟨LinearEquiv.refl ℂ _, fun w f ↦ by simp⟩
  | true =>
    simp only [if_true] at hl ⊢
    refine ⟨subsetComplementLinearEquiv k l hl, ?_⟩
    intro w f
    have hw : totalCoordinateSign w * totalCoordinateSign w = 1 := by
      rcases totalCoordinateSign_one_or_neg w with he | he <;> rw [he] <;> norm_num
    rw [map_smul, subsetComplementLinearEquiv_sign_equivariant, smul_smul, hw, one_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Outside the joint maximal degrees, the fixed-vector representation of the
odd orthogonal exterior tensor is the signed subset representation. Its degree
is the shared exterior degree when the additional coordinate is omitted, and
the complementary degree when that coordinate is present.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBExteriorTensorFixedEquiv [Nonempty J] (k l : ℕ) (additional : Bool)
    (hr : 2 * (k + additional.toNat) ≤ Fintype.card J + 1) (hs : 2 * k ≤ Fintype.card J)
    (hn : ¬(k + additional.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2))
    (hl : if additional then k + l = Fintype.card J else l = k) :
    Representation.Equiv (Representation.quotientToInvariants ρ[k + additional.toNat,k] M) T[l] := by
  let hE := exists_typeBExteriorSubsetEquiv (J := J) k l additional hl
  let E := hE.choose
  let L := typeBExteriorDiagonalLiftEquiv (J := J) k additional hr hs hn
  refine (Representation.Equiv.mk (E.symm.trans L) ?_).symm
  intro q
  refine Quotient.inductionOn q ?_
  intro g
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change typeBExteriorDiagonalLift k additional (E.symm (signedSubsetRepresentation l (σ g) f)) =
    ρ[k + additional.toNat,k] g (typeBExteriorDiagonalLift k additional (E.symm f))
  rw [typeBExteriorDiagonalLift_intertwines, ← map_smul]
  apply congrArg (typeBExteriorDiagonalLift k additional)
  apply E.injective
  rw [E.apply_symm_apply, hE.choose_spec, E.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A fixed-vector identification with a signed subset representation gives
the same identification of the spherical multiplicity. -/
def typeBSphericalEquiv_of_fixedEquiv [Nonempty J] {A : Type*} [AddCommGroup A] [Module ℂ A]
    (τ : Representation ℂ N A) (l : ℕ)
    (ι : Representation.Equiv (Representation.quotientToInvariants τ M) T[l]) :
    Representation.Equiv (normalizerMultiplicityRepresentation M τ (Representation.trivial ℂ N ℂ))
      T[l] := by
  let : Finite ↥M := typeB_splitWeylKernel_finite
  let : Fintype ↥M := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let f := normalizerSphericalMultiplicityEquivDualInvariants M τ
  let g := representationContragredientEquiv ι
  let b := signedSubsetRepresentationSelfDual (ι := J) l
  let r := signedSubsetRepresentation (ι := J) l
  let q := (typeB_splitWeylEquiv (J := J)).toMonoidHom
  have h : Representation.Equiv T[l] (Representation.dual T[l]) :=
    Representation.Equiv.mk b.toLinearEquiv (fun w ↦ by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      have he := LinearMap.congr_fun (b.toIntertwiningMap.isIntertwining r r.dual (q w) x) y
      change b (r (q w) x) y = b x (r ((q w)⁻¹) y) at he
      change b (r (q w) x) y = b x (r (q w⁻¹) y)
      rw [map_inv]
      exact he)
  exact f.trans (g.trans h.symm)

set_option backward.isDefEq.respectTransparency false in
/-- In the same degrees, the full spherical multiplicity is the signed subset
representation of the indicated degree.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
def typeBExteriorTensorSphericalEquiv [Nonempty J] (k l : ℕ) (additional : Bool)
    (hr : 2 * (k + additional.toNat) ≤ Fintype.card J + 1) (hs : 2 * k ≤ Fintype.card J)
    (hn : ¬(k + additional.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2))
    (hl : if additional then k + l = Fintype.card J else l = k) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation M ρ[k + additional.toNat,k] (Representation.trivial ℂ N ℂ))
      T[l] :=
  typeBSphericalEquiv_of_fixedEquiv (J := J) ρ[k + additional.toNat,k] l
    (typeBExteriorTensorFixedEquiv (J := J) k l additional hr hs hn hl)

/-- The whole spherical multiplicity is irreducible outside the joint maximal
degrees for the indicated exterior tensors.

Blueprint: unitary_shimura.type_b_exterior_tensor_multiplicity
-/
theorem typeBExteriorTensorSpherical_irreducible [Nonempty J] (k l : ℕ) (additional : Bool)
    (hr : 2 * (k + additional.toNat) ≤ Fintype.card J + 1) (hs : 2 * k ≤ Fintype.card J)
    (hn : ¬(k + additional.toNat = (Fintype.card J + 1) / 2 ∧ k = Fintype.card J / 2))
    (hl : if additional then k + l = Fintype.card J else l = k) :
    Representation.IsIrreducible
      (normalizerMultiplicityRepresentation M ρ[k + additional.toNat,k] (Representation.trivial ℂ N ℂ)) := by
  have hl' : l ≤ Fintype.card J := by
    cases additional
    · simp only [Bool.false_eq_true, if_false] at hl
      omega
    · simp only [if_true] at hl
      omega
  let w := typeB_splitWeylEquiv (J := J)
  let r := signedSubsetRepresentation (ι := J) l
  have h : Representation.IsIrreducible T[l] :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective r).mpr
      (signedSubsetRepresentation_irreducible l hl')
  exact @irreducible_of_representationEquiv _ _ _ _ _ _ _ _ _ T[l] h
    (typeBExteriorTensorSphericalEquiv (J := J) k l additional hr hs hn hl)

end Langlands.RealCoveringGroups
