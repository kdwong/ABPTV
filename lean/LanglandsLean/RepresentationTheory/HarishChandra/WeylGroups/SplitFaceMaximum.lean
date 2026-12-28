import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberFaceZero
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanMaximum

/-! # The stabilizer of a face and the fundamental weight coordinates -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  [R.IsRootSystem]
  {x y : Dual ℝ U}

variable [HasCentralRadical ℂ g]

set_option maxHeartbeats 1250000 in
/-- Equality holds for every direction in the linear span of the face.

Blueprint: unitary_shimura.split_face_maximum
-/
theorem SplitCartan.face_maximum (S : SplitCartan P Δ Z) {L : Set ι}
    (hx : IsParabolicallyPositive R.flip Δ.flip L x) (hy : ∀ i ∈ L, y (R.root i) = 0)
    (k : S.compact.L) (hk : P.adjoint (S.compact.a k)⁻¹ (S.A x) = S.A x)
    (i : Δ.support) :
    killingForm ℂ g (S.A (S.d i)) (P.adjoint (S.compact.a k)⁻¹ (S.A y) - S.A y) = 0 := by
  let q := killingForm ℂ g (S.A (S.d i))
  let u := P.adjoint (S.compact.a k)⁻¹
  let f : Dual ℝ (Dual ℝ U) :=
    Complex.reLm.comp (((q - q.comp u).restrictScalars ℝ).comp S.A)
  have hf (v) : f v = (q (S.A v)).re - (q (u (S.A v))).re := rfl
  have h := chamber_face_zero hx hy f (fun z hz ↦ by
    rw [hf]
    exact sub_nonneg.mpr (S.maximum z hz i k)) (by rw [hf]; unfold u; rw [hk,sub_self])
  rw [hf,sub_eq_zero] at h
  rw [map_sub,sub_eq_zero]
  exact Complex.ext h.symm (by rw [S.metric,Complex.ofReal_im,S.real])

end Langlands.RealCoveringGroups.StandardIntegral
