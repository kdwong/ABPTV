import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSelfDual
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitMiddle
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitDeletion

/-! # The Weyl action on a compact exterior tensor orbit

Home node: unitary_shimura.exterior_tensor_orbit_weyl.
-/

noncomputable section

open Matrix Module Set
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "e[" j "]" => Basis.exteriorPower j (Pi.basisFun ℂ ι)
local notation "b[" j "]" => Basis.tensorProduct e[j] e[j]

private theorem exteriorTensorDiagonal_basis (j : ℕ) (S T R : powersetCard ι j) :
    exteriorTensorDiagonal j (b[j] (S, T)) R = if (S, T) = (R, R) then 1 else 0 := by
  simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_apply]

/-- The diagonal map on the full tensor square intertwines the signed
permutation action with the permutation action on subsets.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
theorem exteriorTensorDiagonal_intertwines_signedPermutation
    (j : ℕ) (σ : Equiv.Perm ι) (d : ι → ℤˣ) (A : Module.End ℂ (ι → ℂ))
    (hA : ∀ i, A (Pi.basisFun ℂ ι i) = ((d i : ℤ) : ℂ) • Pi.basisFun ℂ ι (σ i))
    (x : V[j]) :
    exteriorTensorDiagonal j (TensorProduct.map (exteriorPower.map j A)
      (exteriorPower.map j A) x) =
      unsignedSubsetRepresentation j σ (exteriorTensorDiagonal j x) := by
  let P := powersetCard.map j σ.toEmbedding
  let Q := powersetCard.map j σ.symm.toEmbedding
  have hPQ : Function.LeftInverse Q P := by
    intro S
    apply Subtype.ext
    have he : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl ι := by
      ext i
      exact σ.symm_apply_apply i
    simp only [P, Q, powersetCard.val_map, Finset.map_map, he, Finset.map_refl]
  have hQP : Function.RightInverse Q P := by
    intro S
    apply Subtype.ext
    have he : σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl ι := by
      ext i
      exact σ.apply_symm_apply i
    simp only [P, Q, powersetCard.val_map, Finset.map_map, he, Finset.map_refl]
  have hm (S T R : powersetCard ι j) : (P S, P T) = (R, R) ↔ (S, T) = (Q R, Q R) := by
    constructor
    · intro h
      have he := congrArg (Prod.map Q Q) h
      change (Q (P S), Q (P T)) = (Q R, Q R) at he
      rw [hPQ S, hPQ T] at he
      exact he
    · intro h
      have he := congrArg (Prod.map P P) h
      change (P S, P T) = (P (Q R), P (Q R)) at he
      rw [hQP R] at he
      exact he
  have he :
      (exteriorTensorDiagonal j).comp (TensorProduct.map (exteriorPower.map j A)
        (exteriorPower.map j A)) =
        (unsignedSubsetRepresentation j σ).comp (exteriorTensorDiagonal j) := by
    apply b[j].ext
    rintro ⟨S, T⟩
    funext R
    change exteriorTensorDiagonal j
      (TensorProduct.map (exteriorPower.map j A) (exteriorPower.map j A) (b[j] (S, T))) R =
        exteriorTensorDiagonal j (b[j] (S, T)) (Q R)
    by_cases hST : S = T
    · subst T
      rw [exteriorTensor_signedPermutation_diagonal j σ d A hA,
        exteriorTensorDiagonal_basis, exteriorTensorDiagonal_basis]
      exact if_congr (hm S S R) rfl rfl
    · obtain ⟨a, _, ha⟩ := exteriorPower_signedPermutation_basis j σ d A hA S
      obtain ⟨b, _, hb⟩ := exteriorPower_signedPermutation_basis j σ d A hA T
      have hx : TensorProduct.map (exteriorPower.map j A) (exteriorPower.map j A) (b[j] (S, T)) =
          (a * b) • b[j] (P S, P T) := by
        simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, ha, hb, P,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
        rw [mul_comm b a]
      have hne : (P S, P T) ≠ (R, R) := by
        intro h
        exact hST (hPQ.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
      rw [hx, map_smul, Pi.smul_apply, exteriorTensorDiagonal_basis, exteriorTensorDiagonal_basis,
        if_neg hne, if_neg (mt (hm S T R).mpr hne), smul_zero]
  exact LinearMap.congr_fun he x


local notation "SLR" => Matrix.SpecialLinearGroup ι ℝ
local notation "SO" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "A" => specialLinearDiagonalCartan ι
local notation "K" => specialLinearOrthogonalSubgroup ι
set_option quotPrecheck false in
local notation "N" => (show Subgroup SLR from K ⊓ Subgroup.normalizer (A : Set SLR))
set_option quotPrecheck false in
local notation "S" => (A).subgroupOf N
local notation "D" => (determinantOneDiagonalSigns ι : Type _)
local notation "rN" => (typeACompactNormalizerToOrthogonal (ι := ι))
local notation "L[" j "," x "]" => compactExteriorTensorOrbitSpan j x

omit [LinearOrder ι] in
/-- The image of the Cartan denominator in the special orthogonal group
is the subgroup of determinant-one diagonal signs.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
theorem typeACompactNormalizer_denominator_range :
    ((rN).comp (S).subtype).range = (diagonalSignsToSpecialOrthogonal (ι := ι)).range := by
  ext g
  constructor
  · rintro ⟨m, rfl⟩
    apply (mem_diagonalSignsToSpecialOrthogonal_range_iff _).mpr
    obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, m.val.val.val = Matrix.diagonal a := m.property
    intro b _ _
    change Commute (rN m.val).val (Matrix.diagonal b)
    rw [typeACompactNormalizerToOrthogonal_matrix, ha]
    exact Matrix.commute_diagonal _ _
  · rintro ⟨d, rfl⟩
    let g := diagonalSignsToSpecialOrthogonal d
    let u := specialOrthogonalToSpecialLinear ι g
    have hu : u ∈ A := by
      change ∃ a : ι → ℝ, u.val = Matrix.diagonal a
      exact ⟨fun i ↦ ((d.val i : ℤ) : ℝ), rfl⟩
    let n : ↥N := ⟨u, ⟨g, rfl⟩, (A).le_normalizer hu⟩
    refine ⟨⟨n, hu⟩, Subtype.ext ?_⟩
    change (rN n).val = g.val
    rw [typeACompactNormalizerToOrthogonal_matrix]
    rfl

/-- The diagonal projection intertwines the action of the actual compact
normalizer with its coordinate permutation action.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
theorem exteriorTensorDiagonal_intertwines_typeACompactNormalizer
    (j : ℕ) (g : ↥N) (x : V[j]) :
    exteriorTensorDiagonal j (compactExteriorTensorRepresentation j (rN g) x) =
      unsignedSubsetRepresentation j (typeACompactNormalizerPermutation g)
        (exteriorTensorDiagonal j x) := by
  obtain ⟨d, hd⟩ := typeACompactNormalizerPermutation_entries g
  let B := ((rN g).val.map (algebraMap ℝ ℂ)).toLin'
  change exteriorTensorDiagonal j
    (TensorProduct.map (exteriorPower.map j B) (exteriorPower.map j B) x) = _
  apply exteriorTensorDiagonal_intertwines_signedPermutation j _ d B
  intro i
  ext l
  change (((rN g).val.map (algebraMap ℝ ℂ)).toLin' (Pi.basisFun ℂ ι i)) l = _
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply, typeACompactNormalizerToOrthogonal_matrix, hd, Pi.smul_apply,
    Pi.basisFun_apply, Pi.single_apply]
  by_cases h : l = typeACompactNormalizerPermutation g i <;> simp [h]

set_option quotPrecheck false in
local notation "ρN[" j "]" => (compactExteriorTensorRepresentation (ι := ι) j).comp rN
set_option quotPrecheck false in
local notation "I[" j "]" => Representation.invariants (k := ℂ) (G := ↥S) (V := V[j])
  ((ρN[j]).comp (S).subtype)
set_option quotPrecheck false in
local notation "ρW[" j "]" => Representation.quotientToInvariants
  (k := ℂ) (G := ↥N) (V := V[j]) (ρN[j]) S

omit [LinearOrder ι] in
private theorem typeAExteriorTensor_mem_invariants_iff
    (j : ℕ) (v : V[j]) :
    v ∈ I[j] ↔ v ∈ Representation.invariants (k := ℂ) (G := D) (V := V[j])
      (compactExteriorTensorSignRepresentation j) := by
  rw [Representation.mem_invariants, Representation.mem_invariants]
  constructor
  · intro h d
    have hm : diagonalSignsToSpecialOrthogonal d ∈ ((rN).comp (S).subtype).range := by
      rw [typeACompactNormalizer_denominator_range]
      exact ⟨d, rfl⟩
    obtain ⟨m, hm⟩ := hm
    have he := h m
    change compactExteriorTensorRepresentation j (rN m.val) v = v at he
    change rN m.val = diagonalSignsToSpecialOrthogonal d at hm
    rw [hm] at he
    exact he
  · intro h m
    have hd : rN m.val ∈ (diagonalSignsToSpecialOrthogonal (ι := ι)).range := by
      rw [← typeACompactNormalizer_denominator_range]
      exact ⟨m, rfl⟩
    obtain ⟨d, hd⟩ := hd
    change compactExteriorTensorRepresentation j (rN m.val) v = v
    rw [← hd]
    exact h d

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private def typeACompactExteriorTensorOrbitWeylSubrepresentation (j : ℕ) (x : V[j]) :
    Subrepresentation (ρW[j]) where
  toSubmodule := (L[j,x]).toSubmodule.comap (I[j]).subtype
  apply_mem_toSubmodule := by
    intro q
    refine Quotient.inductionOn q ?_
    intro g v hv
    change v.val ∈ (L[j,x]).toSubmodule at hv
    change compactExteriorTensorRepresentation j (rN g) v.val ∈ (L[j,x]).toSubmodule
    exact (L[j,x]).apply_mem_toSubmodule (rN g) hv

/-- The Weyl representation on the Cartan-fixed part of a compact orbit
span is the restriction of the quotient action on the ambient fixed space.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
abbrev typeACompactExteriorTensorOrbitWeylRepresentation (j : ℕ) (x : V[j]) :=
  (typeACompactExteriorTensorOrbitWeylSubrepresentation j x).toRepresentation

local notation "rW[" j "," x "]" => typeACompactExteriorTensorOrbitWeylRepresentation j x
set_option quotPrecheck false in
local notation "T[" k "]" => (twoRowDeletionKernel (ι := ι) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := ι)).toMonoidHom

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal projection on the Cartan-fixed part of an isotropic
compact orbit intertwines the Weyl action with the two-row deletion
representation.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
def typeACompactExteriorTensorOrbitWeylDiagonal [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let w := coordinatePairWedge p c
    Representation.IntertwiningMap (rW[k+1,w ⊗ₜ[ℂ] w]) T[k] := by
  intro w
  let x := w ⊗ₜ[ℂ] w
  let U := (typeACompactExteriorTensorOrbitWeylSubrepresentation (k + 1) x).toSubmodule
  let d := exteriorTensorDiagonal (ι := ι) (k + 1)
  let F := d.comp ((I[k+1]).subtype.comp U.subtype)
  have hker (v : U) : F v ∈ LinearMap.ker (subsetDeletion (ι := ι) k) := by
    rw [← diagonal_compactExteriorTensorOrbitInvariants_eq_subsetDeletion_ker k p c hc hcard]
    exact ⟨v.val.val, ⟨v.property,
      (typeAExteriorTensor_mem_invariants_iff _ _).mp v.val.property⟩, rfl⟩
  refine ⟨F.codRestrict _ hker, ?_⟩
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change d (compactExteriorTensorRepresentation (k + 1) (rN g) v.val.val) =
    unsignedSubsetRepresentation (k + 1) (typeACompactWeylEquiv (QuotientGroup.mk g))
      (d v.val.val)
  rw [typeACompactWeylEquiv_mk]
  exact exteriorTensorDiagonal_intertwines_typeACompactNormalizer _ g _

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Weyl-equivariant diagonal projection is surjective, including in
middle degree.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
theorem typeACompactExteriorTensorOrbitWeylDiagonal_surjective [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    Function.Surjective (typeACompactExteriorTensorOrbitWeylDiagonal k p c hc hcard) := by
  intro y
  have hy := y.property
  change y.val ∈ LinearMap.ker (subsetDeletion (ι := ι) k) at hy
  rw [← diagonal_compactExteriorTensorOrbitInvariants_eq_subsetDeletion_ker k p c hc hcard] at hy
  obtain ⟨v, ⟨hv, hv'⟩, he⟩ := hy
  exact ⟨⟨⟨v, (typeAExteriorTensor_mem_invariants_iff _ _).mpr hv'⟩, hv⟩,
    Subtype.ext he⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Below middle degree the Cartan-fixed orbit span is Weyl-equivalent to
the two-row deletion representation.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
def typeACompactExteriorTensorOrbitWeylEquiv [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) (hcard : 2 * (k + 1) < Fintype.card ι) :
    let w := coordinatePairWedge p c
    Representation.Equiv (rW[k+1,w ⊗ₜ[ℂ] w]) T[k] := by
  intro w
  let f := typeACompactExteriorTensorOrbitWeylDiagonal k p c hc hcard.le
  refine f.ofBijective ⟨?_,
    typeACompactExteriorTensorOrbitWeylDiagonal_surjective k p c hc hcard.le⟩
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact exteriorTensorDiagonal_injOn_sign_invariants hcard.ne.symm
    ((typeAExteriorTensor_mem_invariants_iff _ _).mp x.val.property)
    ((typeAExteriorTensor_mem_invariants_iff _ _).mp y.val.property)
    (congrArg Subtype.val he)


set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every allowed degree, the Cartan-fixed isotropic compact orbit span
is Weyl-equivalent to the two-row deletion representation.

Blueprint: unitary_shimura.exterior_tensor_orbit_weyl
-/
def typeACompactExteriorTensorOrbitWeylEquiv_of_card_le [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ a, c a * c a = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let w := coordinatePairWedge p c
    Representation.Equiv (rW[k+1,w ⊗ₜ[ℂ] w]) T[k] := by
  intro w
  by_cases h : 2 * (k + 1) = Fintype.card ι
  · let f := typeACompactExteriorTensorOrbitWeylDiagonal k p c hc hcard
    refine f.ofBijective ⟨?_,
      typeACompactExteriorTensorOrbitWeylDiagonal_surjective k p c hc hcard⟩
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    have hm : (k + 1) + (k + 1) = Fintype.card ι := by omega
    exact exteriorTensorDiagonal_injOn_middle_compactOrbitInvariants hm p c hc
      ⟨x.property, (typeAExteriorTensor_mem_invariants_iff _ _).mp x.val.property⟩
      ⟨y.property, (typeAExteriorTensor_mem_invariants_iff _ _).mp y.val.property⟩
      (congrArg Subtype.val he)
  · exact typeACompactExteriorTensorOrbitWeylEquiv k p c hc (lt_of_le_of_ne hcard h)


section Spherical

open Representation

local instance orbitSpanModule (j : ℕ) (x : V[j]) : Module ℂ ↥(L[j,x]).toSubmodule :=
  (L[j,x]).toSubmodule.module

local instance orbitSpanAddCommGroup (j : ℕ) (x : V[j]) : AddCommGroup ↥(L[j,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance orbitWeylSpanModule (j : ℕ) (x : V[j]) :
    Module ℂ ↥(typeACompactExteriorTensorOrbitWeylSubrepresentation j x).toSubmodule :=
  (typeACompactExteriorTensorOrbitWeylSubrepresentation j x).toSubmodule.module

local instance orbitWeylSpanAddCommGroup (j : ℕ) (x : V[j]) :
    AddCommGroup ↥(typeACompactExteriorTensorOrbitWeylSubrepresentation j x).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

omit [LinearOrder ι] in
private theorem typeACompactNormalizer_denominator_finite : Finite ↥S := by
  let f : ↥S →* SO := (rN).comp (S).subtype
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun x : SO ↦ x.val) h
    change (rN a.val).val = (rN b.val).val at he
    simpa only [typeACompactNormalizerToOrthogonal_matrix] using he
  have hfin : Finite ↥f.range := by
    change Finite ↥((rN).comp (S).subtype).range
    rw [typeACompactNormalizer_denominator_range]
    exact Finite.of_surjective _ (diagonalSignsToSpecialOrthogonal (ι := ι)).rangeRestrict_surjective
  exact Finite.of_injective f.rangeRestrict (MonoidHom.rangeRestrict_injective_iff.mpr hf)


omit [LinearOrder ι] in
/-- The compact intersection with the determinant-one diagonal Cartan
in the standard type A matrix group is finite.

Blueprint: unitary_shimura.exterior_tensor_orbit_spherical
-/
theorem finite_typeACompactCartanIntersection : Finite ↥(A ⊓ K) := by
  let : Finite ↥S := typeACompactNormalizer_denominator_finite
  let e := (normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))
  exact Finite.of_equiv _ e.toEquiv

omit [LinearOrder ι] in
/-- The compact orbit span, regarded as a representation of the actual
special orthogonal subgroup of the real special linear group.

Blueprint: unitary_shimura.exterior_tensor_orbit_spherical
-/
abbrev typeACompactExteriorTensorOrbitRepresentation (j : ℕ) (x : V[j]) :
    Representation ℂ ↥K ↥(L[j,x]).toSubmodule :=
  (L[j,x]).toRepresentation.comp
    (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := ι)).symm.toMonoidHom

set_option quotPrecheck false in
local notation "rK[" j "," x "]" => typeACompactExteriorTensorOrbitRepresentation j x
set_option quotPrecheck false in
local notation "rO[" j "," x "]" => compactNormalizerTypeRestriction (F := ↥(L[j,x]).toSubmodule) A K (rK[j,x])
set_option quotPrecheck false in
local notation "sph[" j "," x "]" =>
  compactMultiplicityRepresentation (V := ↥(L[j,x]).toSubmodule) (μ := rK[j,x])
    (trivial_comp_cartan_inclusion A K)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
omit [LinearOrder ι] in
/-- The Cartan-fixed vectors in the orbit span carry the same quotient
action as the orbit vectors in the ambient Cartan-fixed space.

Blueprint: unitary_shimura.exterior_tensor_orbit_spherical
-/
def typeACompactExteriorTensorOrbitFixedEquiv (j : ℕ) (x : V[j]) :
    Representation.Equiv (Representation.quotientToInvariants (rO[j,x]) S) (rW[j,x]) := by
  let O := (L[j,x]).toSubmodule
  let J := Representation.invariants (k := ℂ) (G := ↥S) (V := ↥O)
    ((rO[j,x]).comp (S).subtype)
  let U := (typeACompactExteriorTensorOrbitWeylSubrepresentation j x).toSubmodule
  have hforward (v : J) : v.val.val ∈ I[j] := by
    intro m
    have hm := congrArg (fun w : O ↦ w.val) (v.property m)
    exact hm
  have hback (v : U) :
      (⟨v.val.val, v.property⟩ : O) ∈ J := by
    intro m
    apply Subtype.ext
    exact v.val.property m
  let e : J ≃ₗ[ℂ] U :=
    { toFun := fun v ↦ ⟨⟨v.val.val, hforward v⟩, v.val.property⟩
      invFun := fun v ↦ ⟨⟨v.val.val, v.property⟩, hback v⟩
      left_inv := fun v ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun v ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  refine Representation.Equiv.mk e ?_
  intro q
  refine Quotient.inductionOn q ?_
  intro g
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply Subtype.ext
  rfl

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private def typeADeletionSelfDual [Nonempty ι] (k : ℕ) :
    Representation.Equiv T[k] (Representation.dual T[k]) := by
  let ρ := (twoRowDeletionKernel (ι := ι) k).toRepresentation
  let e := twoRowDeletionKernelSelfDual (ι := ι) k
  let q := (typeACompactWeylEquiv (ι := ι)).toMonoidHom
  refine Representation.Equiv.mk e.toLinearEquiv ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h := e.toIntertwiningMap.isIntertwining ρ ρ.dual (q g) x
  have he := LinearMap.congr_fun h y
  change e (ρ (q g) x) y = e x (ρ ((q g)⁻¹) y) at he
  change e (ρ (q g) x) y = e x (ρ (q g⁻¹) y)
  rw [map_inv, he]

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The spherical multiplicity of the isotropic exterior tensor orbit span
is the two-row deletion representation for the actual type A Weyl quotient.

Blueprint: unitary_shimura.exterior_tensor_orbit_spherical
-/
def typeACompactExteriorTensorOrbitSphericalEquiv [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ i, c i * c i = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let w := coordinatePairWedge p c
    Representation.Equiv sph[k+1,w ⊗ₜ[ℂ] w] T[k] := by
  intro w
  let x := w ⊗ₜ[ℂ] w
  letI : Finite ↥S := typeACompactNormalizer_denominator_finite
  letI : Fintype ↥S := Fintype.ofFinite _
  letI : Invertible (Fintype.card ↥S : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let e := sphericalCompactMultiplicityEquivDualInvariants A K (rK[k+1,x])
  let f := (typeACompactExteriorTensorOrbitFixedEquiv (k + 1) x).trans
    (typeACompactExteriorTensorOrbitWeylEquiv_of_card_le k p c hc hcard)
  exact e.trans ((representationContragredientEquiv f).trans (typeADeletionSelfDual k).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction through the orthogonal matrix action of the type A compact
normalizer gives the two-row spherical multiplicity of the isotropic orbit.

Blueprint: unitary_shimura.exterior_tensor_orbit_spherical
-/
def typeAExteriorTensorOrbitNormalizerSphericalEquiv [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ i, c i * c i = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let w := coordinatePairWedge p c
    let O := L[k+1,w ⊗ₜ[ℂ] w]
    Representation.Equiv
      (normalizerMultiplicityRepresentation S (O.toRepresentation.comp rN)
        (Representation.trivial ℂ N ℂ)) T[k] := by
  intro w O
  let q := trivial_comp_cartan_inclusion A K
  let e := compactMultiplicityRepresentationEquivNormalizer
    (μ := rK[k+1,w ⊗ₜ[ℂ] w]) q
  exact e.trans (typeACompactExteriorTensorOrbitSphericalEquiv k p c hc hcard)



omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
private theorem representation_irreducible_of_equiv {G X Y : Type*} [Group G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G X} {σ : Representation ℂ G Y} (e : ρ.Equiv σ)
    (hσ : IsIrreducible σ) : IsIrreducible ρ := by
  let F := Submodule.orderIsoMapComap e.toLinearEquiv
  let fwd (P : Subrepresentation ρ) : Subrepresentation σ :=
    { toSubmodule := F P.toSubmodule
      apply_mem_toSubmodule := by
        intro g y hy
        change y ∈ P.toSubmodule.map e.toLinearMap at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨ρ g x, P.apply_mem_toSubmodule g hx,
          e.toIntertwiningMap.isIntertwining ρ σ g x⟩ }
  let back (Q : Subrepresentation σ) : Subrepresentation ρ :=
    { toSubmodule := F.symm Q.toSubmodule
      apply_mem_toSubmodule := by
        intro g x hx
        change e x ∈ Q.toSubmodule at hx
        change e (ρ g x) ∈ Q.toSubmodule
        have he : e (ρ g x) = σ g (e x) :=
          e.toIntertwiningMap.isIntertwining ρ σ g x
        rw [he]
        exact Q.apply_mem_toSubmodule g hx }
  let E : Subrepresentation ρ ≃o Subrepresentation σ :=
    { toFun := fwd
      invFun := back
      left_inv := fun P ↦ Subrepresentation.toSubmodule_injective (F.symm_apply_apply P.toSubmodule)
      right_inv := fun Q ↦ Subrepresentation.toSubmodule_injective (F.apply_symm_apply Q.toSubmodule)
      map_rel_iff' := fun {P Q} ↦ F.le_iff_le }
  exact (OrderIso.isSimpleOrder_iff E).mpr hσ

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The spherical multiplicity of each isotropic exterior tensor orbit
span is irreducible under the type A Weyl quotient.

Blueprint: unitary_shimura.exterior_tensor_orbit_spherical
-/
theorem typeACompactExteriorTensorOrbitSpherical_irreducible [Nonempty ι]
    (k : ℕ) (p : Fin (k + 1) × Bool ↪ ι) (c : Fin (k + 1) → ℂ)
    (hc : ∀ i, c i * c i = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let w := coordinatePairWedge p c
    IsIrreducible sph[k+1,w ⊗ₜ[ℂ] w] := by
  intro w
  let q := typeACompactWeylEquiv (ι := ι)
  let r := sph[k+1,w ⊗ₜ[ℂ] w]
  let t := T[k]
  have ht : IsIrreducible t := (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mpr
    (twoRowDeletionKernel_irreducible hcard)
  let e : Representation.Equiv r t :=
    typeACompactExteriorTensorOrbitSphericalEquiv k p c hc hcard
  exact representation_irreducible_of_equiv e ht

end Spherical

end Langlands.RealCoveringGroups
