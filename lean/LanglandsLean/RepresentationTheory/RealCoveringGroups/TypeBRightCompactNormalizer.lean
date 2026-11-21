import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteCompactCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyPlaneRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import Mathlib.GroupTheory.Index

/-! The actual right compact monomial normalizer and its permutation quotient. -/

noncomputable section

open Matrix RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false

variable {n : ℕ} {R : Type*} [Group R]

local notation "J" => Fin (n + 1)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "Nₐ" => (K ⊓ Subgroup.normalizer (A : Set SL) : Subgroup SL)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

/-- The actual right monomial normalizer is the inverse image of the
matrix special linear compact normalizer under the orthogonal projection. -/
def typeBRightCompactNormalizer : Subgroup R :=
  (Nₐ).comap ((specialOrthogonalToSpecialLinear J).comp C.proj)

local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "Γ" => C.preimage Dₛ

/-- Projection of the right compact monomial normalizer to its actual
matrix normalizer. -/
def typeBRightCompactMatrixNormalizerProjection : Nᵣ →* Nₐ :=
  ((specialOrthogonalToSpecialLinear J).comp C.proj).subgroupComap Nₐ

local notation "p" => typeBRightCompactMatrixNormalizerProjection C

set_option backward.isDefEq.respectTransparency false in
/-- Every monomial compact matrix lifts to the actual right normalizer. -/
theorem typeBRightCompactMatrixNormalizerProjection_surjective : Function.Surjective p := by
  intro g
  obtain ⟨r, hr⟩ := C.surjective (typeACompactNormalizerToOrthogonal g)
  have hmat : specialOrthogonalToSpecialLinear J (C.proj r) = g.val := by
    apply Subtype.ext
    change (C.proj r).val = g.val.val
    rw [hr, typeACompactNormalizerToOrthogonal_matrix]
  let x : Nᵣ := ⟨r, by
    change specialOrthogonalToSpecialLinear J (C.proj r) ∈ Nₐ
    rw [hmat]
    exact g.property⟩
  exact ⟨x, Subtype.ext hmat⟩

/-- The coordinate permutation of the actual right monomial normalizer. -/
def typeBRightCompactNormalizerPermutation : Nᵣ →* Equiv.Perm J :=
  (typeACompactNormalizerPermutation (ι := J)).comp p

local notation "w" => typeBRightCompactNormalizerPermutation C

/-- Every coordinate permutation occurs in the actual right normalizer. -/
theorem typeBRightCompactNormalizerPermutation_surjective : Function.Surjective w :=
  typeACompactNormalizerPermutation_surjective.comp
    (typeBRightCompactMatrixNormalizerProjection_surjective C)

/-- The full actual covering Cartan lies in the right monomial normalizer. -/
theorem typeBRightCompactCartan_le_normalizer : Γ ≤ Nᵣ := by
  intro r hr
  have hA : specialOrthogonalToSpecialLinear J (C.proj r) ∈ A := by
    change C.proj r ∈ (A).comap (specialOrthogonalToSpecialLinear J)
    rw [typeA_diagonalCartan_comap_specialOrthogonal]
    exact hr
  exact ⟨⟨C.proj r, rfl⟩, (A).le_normalizer hA⟩

/-- The kernel is exactly the determinant-one diagonal-sign Cartan
inside the actual right normalizer. -/
theorem typeBRightCompactNormalizerPermutation_ker : (w).ker = (Γ).subgroupOf Nᵣ := by
  ext r
  change typeACompactNormalizerPermutation (p r) = 1 ↔ C.proj r.val ∈ Dₛ
  rw [← MonoidHom.mem_ker, typeACompactNormalizerPermutation_ker]
  change specialOrthogonalToSpecialLinear J (C.proj r.val) ∈ A ↔ C.proj r.val ∈ Dₛ
  change C.proj r.val ∈ (A).comap (specialOrthogonalToSpecialLinear J) ↔ _
  rw [typeA_diagonalCartan_comap_specialOrthogonal]

/-- The right monomial quotient is the permutation group on the actual
coordinate set. -/
def typeBRightCompactWeylEquiv : Nᵣ ⧸ (w).ker ≃* Equiv.Perm J :=
  QuotientGroup.quotientKerEquivOfSurjective w
    (typeBRightCompactNormalizerPermutation_surjective C)

@[simp] theorem typeBRightCompactWeylEquiv_mk (g : Nᵣ) :
    typeBRightCompactWeylEquiv C (QuotientGroup.mk g) = w g := rfl

/-- The matrix compact monomial normalizer is finite, since its elements
are determined by a permutation and a finite collection of signs. -/
theorem finite_typeBRight_matrixMonomialNormalizer : Finite Nₐ := by
  classical
  let d (g : Nₐ) : J → ℤˣ := Classical.choose (typeACompactNormalizerPermutation_entries g)
  let parameters (g : Nₐ) := (typeACompactNormalizerPermutation g, d g)
  apply Finite.of_injective parameters
  intro g h hgh
  have hperm := congrArg Prod.fst hgh
  have hsign := congrArg Prod.snd hgh
  change typeACompactNormalizerPermutation g = typeACompactNormalizerPermutation h at hperm
  change d g = d h at hsign
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  have hg := Classical.choose_spec (typeACompactNormalizerPermutation_entries g) i j
  have hh := Classical.choose_spec (typeACompactNormalizerPermutation_entries h) i j
  change g.val.val i j = if i = typeACompactNormalizerPermutation g j then
    ((d g j : ℤ) : ℝ) else 0 at hg
  rw [hperm, hsign] at hg
  exact hg.trans hh.symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual right monomial normalizer is finite; the matrix projection
has finite target and kernel contained in the original double-cover kernel. -/
theorem finite_typeBRightCompactNormalizer : Finite Nᵣ := by
  letI : Finite Nₐ := finite_typeBRight_matrixMonomialNormalizer (n := n)
  letI : Finite C.proj.ker := proj_ker_finite C
  let f : (p).ker → C.proj.ker := fun x ↦ ⟨x.val.val, by
    have hx : p x.val = 1 := x.property
    have hmat := congrArg (fun g : Nₐ ↦ g.val.val) hx
    change (C.proj x.val.val).val = 1 at hmat
    exact Subtype.ext hmat⟩
  letI : Finite (p).ker := Finite.of_injective f (by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : C.proj.ker ↦ z.val) h)))
  exact (MonoidHom.finite_iff_finite_ker_range p).mpr ⟨inferInstance, inferInstance⟩

/-- The actual right covering Cartan is finite. -/
theorem finite_typeBRightCompactCartan : Finite Γ := by
  letI : Finite Nᵣ := finite_typeBRightCompactNormalizer C
  exact Finite.of_injective
    (Subgroup.inclusion (typeBRightCompactCartan_le_normalizer C))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : Nᵣ ↦ (z : R)) h))

section QuarterRotations

variable [TopologicalSpace R] [IsTopologicalGroup R]
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

set_option backward.isDefEq.respectTransparency false in
/-- Every actual lifted coordinate quarter rotation belongs to the right
monomial normalizer and its permutation is the corresponding transposition. -/
theorem typeBRightCompactQuarter_rotation_data (e : U) :
    ∃ q : Nᵣ, q.val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2) ∧
      w q = Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  let f := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  obtain ⟨g, hg, hperm⟩ := exists_typeACompactNormalizer_signedQuarter e
    (f ∘ typeACompactPlaneRotation e) (Or.inl rfl)
  change g.val = specialOrthogonalToSpecialLinear J
    (typeACompactPlaneRotation e (Real.pi / 2)) at hg
  let r := typeACoveredCompactPlaneRotation C hp e (Real.pi / 2)
  have hr : specialOrthogonalToSpecialLinear J (C.proj r) = g.val := by
    rw [show C.proj r = typeACompactPlaneRotation e (Real.pi / 2) from
      typeACoveredCompactPlaneRotation_proj C hp e (Real.pi / 2)]
    exact hg.symm
  let q : Nᵣ := ⟨r, by
    change specialOrthogonalToSpecialLinear J (C.proj r) ∈ Nₐ
    rw [hr]
    exact g.property⟩
  have hpq : p q = g := Subtype.ext hr
  refine ⟨q, rfl, ?_⟩
  change typeACompactNormalizerPermutation (p q) = _
  rw [hpq, hperm]

end QuarterRotations

end Langlands.RealCoveringGroups
