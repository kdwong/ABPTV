import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.BilinearStabilizerScheme
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # The real points of the affine symplectic group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Matrix
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Matrix.Norms.Operator

namespace Langlands.ClassicalAndExceptionalGroups

private def reindexMatrixHomeomorph {i j : Type*} (e : i ≃ j) :
    Matrix i i ℝ ≃ₜ Matrix j j ℝ where
  toEquiv := Matrix.reindex e e
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (e j)).comp (continuous_apply (e i))

/-- The real points of the affine symplectic group, with the real-point
topology, are the existing symplectic matrix group as a topological group.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_real_points
-/
theorem nonempty_symplecticGroupScheme_realPoints_mulHomeomorph (r : ℕ) :
    let G := symplecticGroupScheme ℝ r
    letI : G.X.left.Over (Spec (CommRingCat.of ℝ)) := ⟨G.X.hom⟩
    letI : GrpObj (Scheme.asOver G.X.left (Spec (CommRingCat.of ℝ))) := G.grp
    letI : TopologicalSpace (specOver ℝ ℝ ⟶ G.X) := realPointsTopology G.X.left
    Nonempty ((specOver ℝ ℝ ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin r) ℝ) := by
  let G := symplecticGroupScheme ℝ r
  let T := specOver ℝ ℝ ⟶ G.X
  let J₀ := symplecticFormMatrix ℝ r
  let : G.X.left.Over (Spec (CommRingCat.of ℝ)) := ⟨G.X.hom⟩
  let : GrpObj (Scheme.asOver G.X.left (Spec (CommRingCat.of ℝ))) := G.grp
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : TopologicalSpace T := realPointsTopology G.X.left
  let A := Matrix (Fin (r + r)) (Fin (r + r)) ℝ
  let B := Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ
  let S : A ≃ₐ[ℝ] B := Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm
  let SH : A ≃ₜ B := reindexMatrixHomeomorph finSumFinEquiv.symm
  let ψ : T →* Aˣ := bilinearStabilizerMatrixPointHom ℝ J₀
  have hψ : IsEmbedding ψ := by
    have he : ψ = generalLinearRealPointHom G.X.left (r + r)
        (bilinearStabilizerInclusion J₀) := by
      apply MonoidHom.ext
      intro p
      exact bilinearStabilizerMatrixPointHom_apply ℝ J₀ p
    rw [he]
    have hj : IsClosedImmersion (bilinearStabilizerInclusion J₀).hom.hom.left :=
      TauCeti.CommHopfAlgCat.isClosedImmersion_quotientSpecι
        (TauCeti.GeneralLinear.coordinateHopfAlgebra ℝ (r + r)) (bilinearStabilizerHopfIdeal J₀)
    exact (isClosedEmbedding_generalLinearRealPointHom G.X.left (r + r)
      (bilinearStabilizerInclusion J₀) (hf := hj)).isEmbedding
  have hJ : S (J₀.map (algebraMap ℝ ℝ)) = Matrix.J (Fin r) ℝ := by
    change S J₀ = _
    exact (Matrix.reindex finSumFinEquiv finSumFinEquiv).symm_apply_apply _
  have htranspose (g : A) : S gᵀ = (S g)ᵀ :=
    (Matrix.transpose_reindex _ _ g).symm
  have heq (g : Aˣ) : g ∈ ψ.range ↔ S (g : A) ∈ Matrix.symplecticGroup (Fin r) ℝ := by
    change g ∈ (bilinearStabilizerMatrixPointHom ℝ J₀).range ↔
      S (g : A) ∈ Matrix.symplecticGroup (Fin r) ℝ
    rw [mem_range_bilinearStabilizerMatrixPointHom_iff, SymplecticGroup.mem_iff,
      ← htranspose, ← hJ]
    let J' := J₀.map (algebraMap ℝ ℝ)
    have hm : S ((g : A) * J' * (g : A)ᵀ) = S (g : A) * S J' * S ((g : A)ᵀ) := by
      simp only [map_mul]
    rw [← hm]
    exact S.injective.eq_iff.symm
  let f : T →* Matrix.symplecticGroup (Fin r) ℝ :=
    { toFun p := ⟨S (ψ p : A), (heq (ψ p)).mp ⟨p, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' p q := Subtype.ext (by simp) }
  have hf : IsEmbedding f := by
    have hcomp : IsEmbedding (Subtype.val ∘ f : T → B) :=
      SH.isEmbedding.comp ((Units.isOpenEmbedding_val (R := A)).isEmbedding.comp hψ)
    exact IsEmbedding.subtypeVal.of_comp_iff.mp hcomp
  have hfs : Function.Surjective f := by
    intro x
    let x₀ : Matrix.GeneralLinearGroup (Fin r ⊕ Fin r) ℝ :=
      Matrix.GeneralLinearGroup.mk'' (x : B) (SymplecticGroup.symplectic_det x.property)
    let g : Aˣ := Units.map S.symm.toMonoidHom x₀
    have hg : S (g : A) = (x : B) := S.apply_symm_apply (x : B)
    obtain ⟨p, hp⟩ := (heq g).mpr (by rw [hg]; exact x.property)
    refine ⟨p, Subtype.ext ?_⟩
    change S (ψ p : A) = (x : B)
    rw [hp, hg]
  let e := MulEquiv.ofBijective f ⟨hf.injective, hfs⟩
  have hInv : Continuous (e.symm : Matrix.symplecticGroup (Fin r) ℝ → T) := by
    apply hf.continuous_iff.mpr
    have hcomp : (f : T → Matrix.symplecticGroup (Fin r) ℝ) ∘ e.symm = id :=
      funext e.apply_symm_apply
    rw [hcomp]
    exact continuous_id
  exact ⟨{ e with continuous_toFun := hf.continuous, continuous_invFun := hInv }⟩

end Langlands.ClassicalAndExceptionalGroups
