import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeConnected
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeRealPoints
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Lie charts on the compact symplectic matrix subgroup

Home node: unitary_shimura.symplectic_orthogonal_complex_action.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth

set_option backward.isDefEq.respectTransparency false in
private theorem groupScheme_hom_eq_of_eq_on_realPoints
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] (f g : G ⟶ G)
    (h : ∀ p : Sℝ ⟶ G.X, p ≫ f.hom.hom = p ≫ g.hom.hom) : f = g := by
  let A := (Γ(G.X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra RR G.X
  let : GeometricallyConnected (G.X.left ↘ Spec RR) := ‹GeometricallyConnected G.X.hom›
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : IsDomain (ℂ ⊗[ℝ] A) := isDomain_complexification_of_geometricallyConnected G.X.left
  let : IsDomain A := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A)
    (Algebra.TensorProduct.includeRight_injective Complex.ofReal_injective)
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isAffine
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply sub_eq_zero.mp
  apply regular_eq_zero_of_vanish_on_open G.X.left (U := Set.univ) isOpen_univ ⟨1, trivial⟩
  intro p _
  change realPointsEvaluation G.X.left p (f.hom.hom.left.appTop a - g.hom.hom.left.appTop a) = 0
  have hsub (u v : Γ(G.X.left, ⊤)) :
      realPointsEvaluation G.X.left p (u - v) =
        realPointsEvaluation G.X.left p u - realPointsEvaluation G.X.left p v := by
    simp only [realPointsEvaluation, map_sub]
  rw [hsub, sub_eq_zero]
  have hpull := congrArg (fun q : Sℝ ⟶ G.X ↦ q.left.appTop a) (h p)
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hpull
  exact congrArg (Scheme.ΓSpecIso RR).hom hpull

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The standard orthogonal symplectic group, with its matrix subgroup topology,
has the Lie structure transported from the real fixed subgroup of the algebraic
conjugation involution corresponding to the standard symplectic matrix.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem exists_symplecticOrthogonalSubgroup_lieStructure (r : ℕ) :
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin r))),
      let := c
      LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin r)) := by
  let G := symplecticGroupScheme ℝ r
  let Q := Sℝ ⟶ G.X
  let Sp := Matrix.symplecticGroup (Fin r) ℝ
  let j : Sp := SymplecticGroup.symJ (Fin r) ℝ
  let : Smooth G.X.hom := symplecticGroupScheme_smooth ℝ r
  let : GeometricallyConnected G.X.hom := symplecticGroupScheme_geometricallyConnected ℝ r
  let : TopologicalSpace Q := realPointsTopology G.X.left
  obtain ⟨e₀⟩ := nonempty_symplecticGroupScheme_realPoints_mulHomeomorph r
  let e : Q ≃ₜ* Sp := e₀
  let s : Q := e.symm j
  let θ := MulAut.conj s
  let ϑ : G ⟶ G := (conjugationIsoByRealPoint G.X.left s).hom
  have hθ (x : Q) : θ x = x ≫ ϑ.hom.hom :=
    (realPoint_comp_conjugationByRealPoint G.X.left s x).symm
  have hs : e s = j := e.apply_symm_apply j
  have hj (x : Sp) : (j * j) * x = x * (j * j) := by
    apply Subtype.ext
    change (Matrix.J (Fin r) ℝ * Matrix.J (Fin r) ℝ) * x.val =
      x.val * (Matrix.J (Fin r) ℝ * Matrix.J (Fin r) ℝ)
    rw [Matrix.J_squared, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
  have hθe (x : Q) : e (θ x) = j * e x * j⁻¹ := by
    change e (s * x * s⁻¹) = _
    rw [map_mul, map_mul, map_inv, hs]
  have hθθ (x : Q) : θ (θ x) = x := by
    apply e.injective
    rw [hθe, hθe]
    calc
      j * (j * e x * j⁻¹) * j⁻¹ = (j * j) * e x * (j * j)⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      _ = e x := by rw [hj, mul_inv_cancel_right]
  have hϑ : ϑ ≫ ϑ = 𝟙 G := by
    apply groupScheme_hom_eq_of_eq_on_realPoints G
    intro x
    rw [Grp.comp_hom_hom, ← Category.assoc, ← hθ, ← hθ, hθθ, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨n, c, hLie, _, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hθ
  let := c
  let := hLie
  let K := cartanFixedSubgroup θ
  let f : K →* Sp := e.toMonoidHom.comp K.subtype
  have hf : IsEmbedding f := e.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  let : IsTopologicalGroup Q := realPoints_isTopologicalGroup (G := G.X.left)
  let : IsTopologicalGroup Sp := e.symm.toHomeomorph.isInducing.topologicalGroup e.symm.toMonoidHom
  have hmem (x : Q) : x ∈ K ↔ e x ∈ symplecticOrthogonalSubgroup (Fin r) := by
    rw [symplecticOrthogonalSubgroup_eq_centralizer_symJ, Subgroup.mem_centralizer_singleton_iff]
    change θ x = x ↔ _
    change s * x * s⁻¹ = x ↔ e x * j = j * e x
    rw [mul_inv_eq_iff_eq_mul, ← hs, ← map_mul, ← map_mul, e.injective.eq_iff, eq_comm]
  have heq : f.range = symplecticOrthogonalSubgroup (Fin r) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (hmem x.val).mp x.property
    · intro hy
      have hx : e.symm y ∈ K := (hmem (e.symm y)).mpr (by simpa using hy)
      exact ⟨⟨e.symm y, hx⟩, e.apply_symm_apply y⟩
  refine ⟨n, ?_⟩
  rw [← heq]
  exact ⟨embeddedImageChartedSpace f hf, embeddedImage_lieGroup f hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- The real entries of the defining matrix are smooth in the compact
symplectic Lie structure with the inherited matrix topology.

Blueprint: unitary_shimura.symplectic_orthogonal_complex_action
-/
theorem contMDiff_symplecticOrthogonalSubgroup_entry
    {Idx V : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V ↥(symplecticOrthogonalSubgroup Idx)]
    [LieGroup 𝓘(ℝ, V) ∞ ↥(symplecticOrthogonalSubgroup Idx)] (p q : Idx ⊕ Idx) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun g : symplecticOrthogonalSubgroup Idx ↦ g.val.val p q) := by
  let K := symplecticOrthogonalSubgroup Idx
  let R := Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℝ
  let : CompleteSpace R := FiniteDimensional.complete ℝ R
  let : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out⟩
  let j : K →* Rˣ :=
    { toFun := fun g ↦ ⟨g.val.val, g.val.val.transpose,
        (Matrix.mem_orthogonalGroup_iff (A := g.val.val)).mp g.property,
        (Matrix.mem_orthogonalGroup_iff' (A := g.val.val)).mp g.property⟩
      map_one' := Units.ext rfl
      map_mul' := fun _ _ ↦ Units.ext rfl }
  have hval : Continuous (fun g : K ↦ (g.val.val : R)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hj : Continuous j := Units.continuous_iff.mpr ⟨hval, hval.matrix_transpose⟩
  have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, R) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j hj
  exact (Matrix.entryLinearMap ℝ ℝ p q).toContinuousLinearMap.contMDiff.comp
    (Units.contMDiff_val.comp hs)

end Langlands.RealCoveringGroups
