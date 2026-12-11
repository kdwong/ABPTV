import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorDiagonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The signed subset representation of the compact Weyl quotient

Home node: unitary_shimura.type_c_exterior_tensor_weyl.
-/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "KC" => symplecticOrthogonalSubgroup ι
set_option quotPrecheck false in
local notation "N" => (show Subgroup Sp from KC ⊓ Subgroup.normalizer (A : Set Sp))
set_option quotPrecheck false in
local notation "D" => (A).subgroupOf N
set_option quotPrecheck false in
local notation "inc" => Subgroup.inclusion (show N ≤ KC from inf_le_left)
local notation "W[" k "]" => (⋀[ℂ]^k (ι → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local instance typeCWeylTensorModule (k : ℕ) : Module ℂ V[k] := TensorProduct.instModule

local instance typeCWeylTensorAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option quotPrecheck false in
local notation "r[" k "]" => symplecticCompactExteriorTensorRepresentation (ι := ι) k
set_option quotPrecheck false in
local notation "rN[" k "]" => compactNormalizerTypeRestriction A KC r[k]
set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := ι) k).comp
  (typeCCompactWeylEquiv (ι := ι)).toMonoidHom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Squared normalizer coefficients give the signed-subset action on a square exterior tensor. -/
-- Deliberately unmarked: this is the common fixed-space equivalence for the
-- defining and conjugate defining exterior tensor squares.
def typeCCompactSquareTensorFixedEquiv (B : KC →* Matrix ι ι ℂ) (k : ℕ)
    (hdiag : ∀ x : V[k], (∀ g : KC, g.val.val.IsDiag →
      matrixExteriorTensorRepresentation B k g x = x) ↔ x ∈ exteriorTensorDiagonalSubspace k)
    (hentries : ∀ g : N, let s := typeCCompactNormalizerSignedPermutation g
      ∃ d : ι → ℂ, (∀ i, d i * d i = ((s.left (s.right i) : ℤ) : ℂ)) ∧
        ∀ i j, B (inc g) i j = if i = s.right j then d j else 0) :
    ((compactNormalizerTypeRestriction A KC
      (matrixExteriorTensorRepresentation B k)).quotientToInvariants D).Equiv T[k] := by
  let r := matrixExteriorTensorRepresentation B k
  let U := exteriorTensorDiagonalSubspace (ι := ι) k
  let J := Representation.invariants ((compactNormalizerTypeRestriction A KC r).comp (D).subtype)
  have hfixed (x : V[k]) : x ∈ J ↔ x ∈ U := by
    rw [← hdiag]
    constructor
    · intro h g hg; exact h ⟨⟨g.val, g.property, (A).le_normalizer hg⟩, hg⟩
    · intro h m; exact h (inc m.val) m.property
  let e := LinearEquiv.ofEq J U (Submodule.ext hfixed)
  refine Representation.Equiv.mk (e.trans (exteriorTensorDiagonalFixedEquiv k)) ?_
  intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply LinearMap.ext; intro x
  let s := typeCCompactNormalizerSignedPermutation g
  obtain ⟨d, hd, hB⟩ := hentries g
  have hcol (j : ι) : (B (inc g)).toLin' (Pi.basisFun ℂ ι j) =
      d j • Pi.basisFun ℂ ι (s.right j) := by
    funext i
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, hB]
    by_cases hij : i = s.right j <;> simp [hij, s, Pi.basisFun_apply]
  change exteriorTensorDiagonal k
      (TensorProduct.map (exteriorPower.map k (B (inc g)).toLin')
        (exteriorPower.map k (B (inc g)).toLin') x.val) =
    signedSubsetRepresentation k (typeCCompactWeylEquiv (QuotientGroup.mk g))
      (exteriorTensorDiagonal k x.val)
  rw [typeCCompactWeylEquiv_mk]
  exact LinearMap.congr_fun (exteriorTensorDiagonal_intertwines_signedSubset
    k s d (B (inc g)).toLin' hcol hd) x.val

/-- The Weyl action on the Cartan-fixed vectors in the exterior tensor
square of the defining compact symplectic representation is the signed
subset representation.

Blueprint: unitary_shimura.type_c_exterior_tensor_weyl
-/
def typeCCompactExteriorTensorFixedEquiv (k : ℕ) :
    Representation.Equiv (Representation.quotientToInvariants rN[k] D) T[k] :=
  typeCCompactSquareTensorFixedEquiv symplecticOrthogonalComplexMatrix k
    (symplecticCompactExteriorTensor_fixed_diagonal_iff k)
    typeCCompactNormalizerSignedPermutation_entries


omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
private theorem subsetSign_sq (d : ι → ℤˣ) (I : Finset ι) :
    subsetSign d I * subsetSign d I = 1 := by
  rw [← subsetSign_mul, show d * d = 1 by
    funext i
    change d i * d i = 1
    rcases Int.units_eq_one_or (d i) with h | h <;> simp [h]]
  exact subsetSign_one I

omit [LinearOrder ι] in
set_option backward.isDefEq.respectTransparency false in
/-- The signed subset representation is self-dual for the standard
coordinate bilinear form.

Blueprint: unitary_shimura.type_c_exterior_tensor_weyl
-/
def signedSubsetRepresentationSelfDual (k : ℕ) :
    Representation.Equiv (signedSubsetRepresentation (ι := ι) k)
      (signedSubsetRepresentation (ι := ι) k).dual := by
  classical
  let Q : (powersetCard ι k → ℂ) →ₗ[ℂ] Module.Dual ℂ (powersetCard ι k → ℂ) :=
    dotProductBilin (R := ℂ) (S := ℂ)
  have hQ : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro x hx
    funext i
    let v : powersetCard ι k → ℂ := Pi.single i 1
    have hi := LinearMap.congr_fun hx v
    change (∑ j, x j * v j) = 0 at hi
    simpa [v, Pi.single_apply, mul_ite] using hi
  let E := Q.linearEquivOfInjective hQ Subspace.dual_finrank_eq.symm
  refine Representation.Equiv.mk E ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  let ρ := signedSubsetRepresentation (ι := ι) k
  have hB (u v : powersetCard ι k → ℂ) :
      Q (ρ g u) (ρ g v) = Q u v := by
    let p := subsetPermutation k g.right
    change (∑ I, (subsetSign g.left I.val * u (p.symm I)) *
        (subsetSign g.left I.val * v (p.symm I))) = ∑ I, u I * v I
    calc
      _ = ∑ I, u (p.symm I) * v (p.symm I) := by
        apply Finset.sum_congr rfl
        intro I _
        rw [mul_mul_mul_comm, subsetSign_sq, one_mul]
      _ = _ := Equiv.sum_comp p.symm (fun I ↦ u I * v I)
  change Q (ρ g x) y = Q x (ρ g⁻¹ y)
  have hy : ρ g (ρ g⁻¹ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  simpa only [hy] using hB x (ρ g⁻¹ y)

set_option backward.isDefEq.respectTransparency false in
/-- A self-dual fixed representation determines the full spherical multiplicity. -/
-- Deliberately unmarked: this passes from the specified fixed-space
-- equivalence to the corresponding contravariant spherical multiplicity.
def typeCCompactSphericalEquiv_of_fixedEquiv {X Y B : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [Group B]
    (ρ : Representation ℂ KC X) (τ : Representation ℂ B Y)
    (q : (↥N ⧸ D) →* B) (b : τ.Equiv τ.dual)
    (j : ((compactNormalizerTypeRestriction A KC ρ).quotientToInvariants D).Equiv (τ.comp q)) :
    (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A KC)).Equiv
      (τ.comp q) := by
  letI : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  let e := (normalizerCartanIntersectionEquiv A KC).trans (MulEquiv.subgroupCongr (inf_comm KC A))
  letI : Finite ↥D := Finite.of_equiv ↥(A ⊓ KC) e.symm.toEquiv
  letI : Fintype ↥D := Fintype.ofFinite _
  letI : Invertible (Fintype.card ↥D : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let h : Representation.Equiv (τ.comp q) (Representation.dual (τ.comp q)) :=
    Representation.Equiv.mk b.toLinearEquiv (fun w ↦ by
      simpa only [MonoidHom.comp_apply, Representation.dual_apply, map_inv]
        using b.isIntertwining' (q w))
  exact (sphericalCompactMultiplicityEquivDualInvariants A KC ρ).trans
    ((representationContragredientEquiv j).trans h.symm)

/-- The spherical multiplicity of the compact symplectic exterior tensor
square is the signed subset representation of the actual compact Weyl quotient.

Blueprint: unitary_shimura.type_c_exterior_tensor_weyl
-/
def typeCCompactExteriorTensorSphericalEquiv (k : ℕ) :
    Representation.Equiv
      (compactMultiplicityRepresentation (μ := r[k]) (trivial_comp_cartan_inclusion A KC))
      T[k] :=
  typeCCompactSphericalEquiv_of_fixedEquiv r[k] (signedSubsetRepresentation k)
    (typeCCompactWeylEquiv (ι := ι)).toMonoidHom (signedSubsetRepresentationSelfDual k)
    (typeCCompactExteriorTensorFixedEquiv k)


/-- For every degree at most the number of coordinates, the spherical
multiplicity is irreducible under the actual compact Weyl quotient.

Blueprint: unitary_shimura.type_c_exterior_tensor_weyl
-/
theorem typeCCompactExteriorTensorSpherical_irreducible (k : ℕ) (hk : k ≤ Fintype.card ι) :
    IsIrreducible
      (compactMultiplicityRepresentation (μ := r[k]) (trivial_comp_cartan_inclusion A KC)) := by
  let q := typeCCompactWeylEquiv (ι := ι)
  have ht : IsIrreducible T[k] := (irreducible_comp_surjective_iff
    q.toMonoidHom q.surjective _).mpr (signedSubsetRepresentation_irreducible k hk)
  rw [irreducible_iff_isSimpleModule_asModule] at ht ⊢
  let e := typeCCompactExteriorTensorSphericalEquiv (ι := ι) k
  let q' := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap) e.bijective
  let : IsSimpleModule _ (Representation.asModule T[k]) := ht
  exact IsSimpleModule.congr q'

end Langlands.RealCoveringGroups
