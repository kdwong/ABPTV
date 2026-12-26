import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Algebra.Group.TransferInstance

/-! # Convolution on algebra homomorphisms -/

namespace Langlands.AlgebraicGeometry.HopfConvolution

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Bialgebra R A]

/-- The coordinate formula for convolution of two algebra homomorphisms.

Blueprint: affine_group_schemes.convolution_of_algebra_homs_is_algebra_hom
-/
noncomputable def convAlg {B : Type*} [CommSemiring B] [Algebra R B]
    (f g : A →ₐ[R] B) : A →ₐ[R] B :=
  (Algebra.TensorProduct.lmul' R).comp
    ((Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom R A))

end Langlands.AlgebraicGeometry.HopfConvolution

namespace Langlands.AlgebraicGeometry.AlgHomGroup

variable {R A B : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing B] [Algebra R B]

/-- The identity is the counit followed by the structure map.

Blueprint: affine_group_schemes.algebra_homs_form_group_under_convolution
-/
noncomputable def convOneAlg : A →ₐ[R] B :=
  (Algebra.ofId R B).comp (Bialgebra.counitAlgHom R A)

/-- Transport the convolution group along the canonical bijection.

Blueprint: affine_group_schemes.algebra_homs_form_group_under_convolution
-/
noncomputable instance instGroup : Group (A →ₐ[R] B) where
  toMonoid := (WithConv.equiv (A →ₐ[R] B)).symm.monoid
  inv f := f.comp (HopfAlgebra.antipodeAlgHom R A)
  inv_mul_cancel f := by
    have h := AlgHom.comp_convMul_distrib f (WithConv.toConv (HopfAlgebra.antipodeAlgHom R A))
      (WithConv.toConv (AlgHom.id R A))
    rw [AlgHom.antipode_id_cancel] at h
    exact h.symm.trans (AlgHom.ext fun a ↦ f.commutes (CoalgebraStruct.counit a))

end Langlands.AlgebraicGeometry.AlgHomGroup
