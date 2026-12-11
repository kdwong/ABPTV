import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinCoveredNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordNormalizerHom

/-! The matrix and right spin actions on the original compact normalizer. -/

noncomputable section

open Matrix CliffordAlgebra RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section GeneralNormalizerProjection

set_option autoImplicit false

variable {J : Type} {L R H : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group L] [Group R] [Group H]
local notation "P" => Unit ⊕ J
local notation "i" => (Function.Embedding.inr : J ↪ P)
local notation "N" => orthogonalProductSplitNormalizer i
local notation "w" => orthogonalProductSplitWeylAction i

theorem typeBCoveredNormalizerMatrixProjection_surjective_general
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) :
    Function.Surjective ((((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom)) :=
  ((CL.proj.prodMap CR.proj).subgroupComap_surjective_of_surjective N
    (CL.surjective.prodMap CR.surjective)).comp d.surjective

/-- The original Cartan maps onto the matrix Cartan, with the Cartan
subgroup specified by the kernel equality in the original comparison. -/
theorem typeBCoveredNormalizerMatrixProjection_map_cartan_general
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj)))
    (A : Subgroup H)
    (hA : (((w).comp ((CL.proj.prodMap CR.proj).subgroupComap N)).ker).comap
      d.toMonoidHom = A) :
    A.map ((((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom)) = (w).ker := by
  let t := ((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom
  change (w).ker.comap t = A at hA
  rw [← hA]
  exact Subgroup.map_comap_eq_self_of_surjective
    (typeBCoveredNormalizerMatrixProjection_surjective_general CL CR d) (w).ker

local notation "a" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ a

theorem typeBCoveredNormalizerRightSpin_vector_general
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L) (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) (eR : R ≃* spinGroup Qᵣ)
    (heR : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qᵣ (eR r) : Module.End ℝ (J → ℝ))) (g : H) :
    (complexCoordinateSpinIsometry a ((eR.toMonoidHom.comp ((MonoidHom.snd L R).comp
      (((N).comap (CL.proj.prodMap CR.proj)).subtype.comp d.toMonoidHom))) g)).toLinearMap =
      ((algebraMap ℝ ℂ).mapMatrix
        ((((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom) g).val.2.val).toLin' := by
  change complexCoordinateSpinLinear a (eR (d g).val.2) =
    ((algebraMap ℝ ℂ).mapMatrix (CR.proj (d g).val.2).val).toLin'
  exact complexCoordinateSpinLinear_eq_matrix a _ _ (heR _)

end GeneralNormalizerProjection

variable {J L R H : Type} [Fintype J] [LinearOrder J] [Nonempty J]
  [Group L] [Group R] [Group H]

local notation "P" => Unit ⊕ J
local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type)
local notation "i" => (Function.Embedding.inr : J ↪ P)
local notation "N" => (orthogonalProductSplitNormalizer i : Subgroup (SO[P] × SO[J]))
local notation "w" => orthogonalProductSplitWeylAction i

/-- The matrix action determined by the comparison of the original
normalizer with the inverse image of the matrix normalizer. -/
def typeBCoveredNormalizerMatrixProjection
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) : H →* N :=
  ((CL.proj.prodMap CR.proj).subgroupComap N).comp d.toMonoidHom

#check @typeBCoveredNormalizerMatrixProjection

/-- Every matrix normalizer element has a lift to the original
normalizer under the compact product comparison. -/
theorem typeBCoveredNormalizerMatrixProjection_surjective
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) :
    Function.Surjective (typeBCoveredNormalizerMatrixProjection CL CR d) :=
  typeBCoveredNormalizerMatrixProjection_surjective_general CL CR d

/-- The original Cartan maps onto the matrix Cartan, with the Cartan
subgroup specified by the kernel equality in the original comparison. -/
theorem typeBCoveredNormalizerMatrixProjection_map_cartan
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj)))
    (A : Subgroup H)
    (hA : (((w).comp ((CL.proj.prodMap CR.proj).subgroupComap N)).ker).comap
      d.toMonoidHom = A) :
    A.map (typeBCoveredNormalizerMatrixProjection CL CR d) = (w).ker :=
  typeBCoveredNormalizerMatrixProjection_map_cartan_general CL CR d A hA

local notation "a" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ a

/-- The right spin action on the original compact normalizer. -/
def typeBCoveredNormalizerRightSpin
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) (eR : R ≃* spinGroup Qᵣ) :
    H →* spinGroup Qᵣ :=
  eR.toMonoidHom.comp ((MonoidHom.snd L R).comp
    (((N).comap (CL.proj.prodMap CR.proj)).subtype.comp d.toMonoidHom))

/-- Complexifying the right spin vector action gives precisely the
right matrix action in the original normalizer comparison. -/
theorem typeBCoveredNormalizerRightSpin_vector
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj))) (eR : R ≃* spinGroup Qᵣ)
    (heR : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qᵣ (eR r) : Module.End ℝ (J → ℝ))) (g : H) :
    (complexCoordinateSpinIsometry a (typeBCoveredNormalizerRightSpin CL CR d eR g)).toLinearMap =
      ((algebraMap ℝ ℂ).mapMatrix
        (typeBCoveredNormalizerMatrixProjection CL CR d g).val.2.val).toLin' :=
  typeBCoveredNormalizerRightSpin_vector_general CL CR d eR heR g

end Langlands.RealCoveringGroups
