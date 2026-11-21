import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinCoveredNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordNormalizerHom

/-! The matrix and right spin actions on the original compact normalizer. -/

noncomputable section

open Matrix CliffordAlgebra RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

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
    Function.Surjective (typeBCoveredNormalizerMatrixProjection CL CR d) := by
  intro y
  obtain ⟨l, hl⟩ := CL.surjective y.val.1
  obtain ⟨r, hr⟩ := CR.surjective y.val.2
  have hpair : (CL.proj.prodMap CR.proj) (l, r) = y.val := Prod.ext hl hr
  let x : (N).comap (CL.proj.prodMap CR.proj) := ⟨(l, r), by
    change (CL.proj.prodMap CR.proj) (l, r) ∈ N
    rw [hpair]
    exact y.property⟩
  refine ⟨d.symm x, ?_⟩
  apply Subtype.ext
  change (CL.proj.prodMap CR.proj) (d (d.symm x)).val = y.val
  rw [d.apply_symm_apply]
  exact hpair

/-- The original Cartan maps onto the matrix Cartan, with the Cartan
subgroup specified by the kernel equality in the original comparison. -/
theorem typeBCoveredNormalizerMatrixProjection_map_cartan
    (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
    (d : H ≃* ↥((N).comap (CL.proj.prodMap CR.proj)))
    (A : Subgroup H)
    (hA : (((w).comp ((CL.proj.prodMap CR.proj).subgroupComap N)).ker).comap
      d.toMonoidHom = A) :
    A.map (typeBCoveredNormalizerMatrixProjection CL CR d) = (w).ker := by
  let t := typeBCoveredNormalizerMatrixProjection CL CR d
  have hiff (x : H) : x ∈ A ↔ w (t x) = 1 := by
    rw [← hA]
    rfl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x).mp hx
  · intro hy
    obtain ⟨x, hx⟩ := typeBCoveredNormalizerMatrixProjection_surjective CL CR d y
    refine Subgroup.mem_map.mpr ⟨x, (hiff x).mpr ?_, hx⟩
    exact (congrArg (fun y : N ↦ (w) y) hx).trans hy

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
        (typeBCoveredNormalizerMatrixProjection CL CR d g).val.2.val).toLin' := by
  change complexCoordinateSpinLinear a (eR (d g).val.2) =
    ((algebraMap ℝ ℂ).mapMatrix (CR.proj (d g).val.2).val).toLin'
  exact complexCoordinateSpinLinear_eq_matrix a _ _ (heR _)

end Langlands.RealCoveringGroups
