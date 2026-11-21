import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDMiddleExteriorTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetDuality

/-! # Spherical multiplicities of the equal orthogonal middle exterior tensors

Home node: unitary_shimura.type_d_middle_exterior_tensor.
-/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "N" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
set_option quotPrecheck false in
local notation "M" => (typeD_splitWeylAction (J := J)).ker
set_option quotPrecheck false in
local notation "S[" k "," h "," a "," b "]" => typeDMiddleHodgeSubrepresentation (J := J) k h a b
set_option quotPrecheck false in
local notation "ρ[" k "," h "," a "," b "]" => (S[k,h,a,b]).toRepresentation
set_option quotPrecheck false in
local notation "T[" k "," h "," t "]" =>
  ((evenSignedSubsetEigenspace (ι := J) k h t).toRepresentation.comp
    (typeD_splitWeylEquiv (J := J)).toMonoidHom)

local instance typeDMiddleHodgeSubspaceAddCommGroup (k : ℕ)
    (h : 2 * k = Fintype.card J) (a b : ℂ) :
    AddCommGroup ↥(S[k,h,a,b]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

private theorem middleHodgeProduct_sq (k : ℕ) (a b : ℂ)
    (ha : a * a = (-1 : ℂ)^k) (hb : b * b = (-1 : ℂ)^k) :
    (a * b) * (a * b) = 1 := by
  rw [mul_mul_mul_comm, ha, hb, ← mul_pow]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The spherical multiplicity of a joint middle Hodge eigenspace is the even-signed
subset-complement eigenspace indexed by the product of the Hodge eigenvalues.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
def typeDMiddleHodgeSphericalEquiv [Nonempty J] (k : ℕ) (h : 2 * k = Fintype.card J)
    (a b : ℂ) (ha : a * a = (-1 : ℂ)^k) (hb : b * b = (-1 : ℂ)^k) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation M ρ[k,h,a,b] (Representation.trivial ℂ N ℂ))
      T[k,h,a*b] := by
  let : Finite ↥M := typeD_splitWeylKernel_finite
  let : Fintype ↥M := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hb₀ : b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hb
    exact (pow_ne_zero _ (by norm_num)) hb.symm
  let f := normalizerSphericalMultiplicityEquivDualInvariants M ρ[k,h,a,b]
  let g := representationContragredientEquiv
    (typeDMiddleHodgeFixedEquiv (J := J) k h a b hb₀ hb)
  let q := (typeD_splitWeylEquiv (J := J)).toMonoidHom
  let j := evenSignedSubsetEigenspaceSelfDual k h (a * b) (middleHodgeProduct_sq k a b ha hb) q
  exact f.trans (g.trans j.symm)

/-- At each pair of middle Hodge eigenvalues, the whole spherical multiplicity
is irreducible.

Blueprint: unitary_shimura.type_d_middle_exterior_tensor
-/
theorem typeDMiddleHodgeSpherical_irreducible [Nonempty J] (k : ℕ)
    (h : 2 * k = Fintype.card J) (a b : ℂ)
    (ha : a * a = (-1 : ℂ)^k) (hb : b * b = (-1 : ℂ)^k) :
    Representation.IsIrreducible
      (normalizerMultiplicityRepresentation M ρ[k,h,a,b] (Representation.trivial ℂ N ℂ)) := by
  let w := typeD_splitWeylEquiv (J := J)
  let σ := (evenSignedSubsetEigenspace (ι := J) k h (a * b)).toRepresentation
  let : Representation.IsIrreducible (σ.comp w.toMonoidHom) :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective σ).mpr
      (evenSignedSubsetEigenspace_irreducible k h (a * b) (middleHodgeProduct_sq k a b ha hb))
  exact irreducible_of_representationEquiv (typeDMiddleHodgeSphericalEquiv k h a b ha hb)

end Langlands.RealCoveringGroups
