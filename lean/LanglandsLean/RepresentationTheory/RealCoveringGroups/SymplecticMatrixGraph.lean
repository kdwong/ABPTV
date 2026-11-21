import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCompactImage

/-! # Finite central graph integration in symplectic type -/

noncomputable section

open Matrix LieGroups LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [T2Space G] [ConnectedSpace G] [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => skewAdjointMatricesLieSubalgebra (Matrix.J ι ℝ)
local notation "Iₘ" => 𝓘(ℝ, M)

local instance (priority := 2000) symplecticGraphMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance symplecticGraphMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance symplecticGraphRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The symplectic matrix graph integrates the given Lie equivalence on a
finite central cover. Its matrix projection takes the source kernel into
the two scalar matrices and realizes the prescribed Lie differential and
exponential formula.

Blueprint: unitary_shimura.symplectic_matrix_cartan
-/
theorem exists_symplecticMatrixGraph_of_lieEquiv (i₀ : ι)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔭) :
    let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp ((𝔰𝔭).incl.comp d.toLieHom)
    ∃ A : LieHomomorphismGraphIntegration φ,
      let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
      let p := A.sourceHom
      let f := A.targetHom
      let dp := homLieDifferential (I := Iₐ) (J := I) p
      IsCoveringMap p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        (∀ k : p.ker, (f k.val : M) = 1 ∨ (f k.val : M) = -1) ∧
        ∃ F : A.Carrier →* Matrix.symplecticGroup ι ℝ,
          (∀ x, (F x : M) = (f x : M)) ∧
          (∀ X, matrixGroupLieDifferential f A.contMDiff_targetHom X = (d (dp X) : M)) ∧
          ∀ X, (F (lieGroupExp (I := Iₐ) X) : M) = NormedSpace.exp (d (dp X) : M) := by
  classical
  intro φ
  obtain ⟨A, hp, hform, hd⟩ := exists_orthogonalMatrixGraph_of_lieEquiv
    (Matrix.J ι ℝ) (Matrix.isUnit_det_J ι ℝ).ne_zero d
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup Iₐ ∞
  let p := A.sourceHom
  let f := A.targetHom
  let dp := homLieDifferential (I := Iₐ) (J := I) p
  let F : A.Carrier →* Matrix.symplecticGroup ι ℝ :=
    { toFun := fun x ↦ ⟨f x, SymplecticGroup.mem_iff'.mpr (hform x).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := Subtype.ext (by simp) }
  have hcomm (k : p.ker) (X : M) (hX : X ∈ 𝔰𝔭) : Commute (f k.val : M) X := by
    obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective (d.symm ⟨X, hX⟩)
    have hk : p k.val = 1 := k.property
    have hAdj : lieAdjoint (I := Iₐ) k.val Y = Y := by
      apply A.sourceDifferential_bijective.injective
      change homLieDifferential (I := Iₐ) (J := I) p (lieAdjoint (I := Iₐ) k.val Y) =
        homLieDifferential (I := Iₐ) (J := I) p Y
      rw [homLieDifferential_adjoint p A.contMDiff_sourceHom, hk, lieAdjoint_one]
      rfl
    have hY' : matrixGroupLieDifferential f A.contMDiff_targetHom Y = X := by
      rw [hd, hY, d.apply_symm_apply]
    have he : matrixGroupLieDifferential f A.contMDiff_targetHom
        (lieAdjoint (I := Iₐ) k.val Y) = X := by rw [hAdj, hY']
    change unitsLieAlgebraEquiv
      (homLieDifferential (I := Iₐ) (J := Iₘ) f (lieAdjoint (I := Iₐ) k.val Y)) = X at he
    rw [homLieDifferential_adjoint f A.contMDiff_targetHom, unitsLieAlgebraEquiv_lieAdjoint] at he
    change (f k.val : M) * matrixGroupLieDifferential f A.contMDiff_targetHom Y *
      (↑((f k.val)⁻¹) : M) = X at he
    rw [hY'] at he
    have h := congrArg (fun T : M ↦ T * (f k.val : M)) he
    rw [Matrix.mul_assoc ((f k.val : M) * X), Units.inv_mul, Matrix.mul_one] at h
    exact h
  have hscalar (k : p.ker) : (f k.val : M) = 1 ∨ (f k.val : M) = -1 :=
    eq_one_or_neg_one_of_commutes_symplecticLie i₀ (F k.val) (hcomm k)
  let v : p.ker → {m : M // m ∈ ({1, -1} : Finset M)} :=
    fun k ↦ ⟨f k.val, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hscalar k⟩
  have hvi : Function.Injective v := by
    intro x y h
    apply Subtype.ext
    apply A.presentation.injective
    exact Prod.ext (x.property.trans y.property.symm) (Units.ext (congrArg Subtype.val h))
  refine ⟨A, hp, ker_le_center_of_isCoveringMap p hp, Finite.of_injective v hvi,
    hscalar, F, fun _ ↦ rfl, hd, ?_⟩
  intro X
  change (f (lieGroupExp (I := Iₐ) X) : M) = _
  rw [lieGroupExp_naturality f A.contMDiff_targetHom, units_val_lieGroupExp]
  exact congrArg NormedSpace.exp (hd X)

set_option backward.isDefEq.respectTransparency false in
/-- The symplectic projection of the graph is continuous and has central kernel.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem symplecticMatrixGraph_projection_continuous_and_ker_le_center
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔭) :
    let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp ((𝔰𝔭).incl.comp d.toLieHom)
    ∀ (A : LieHomomorphismGraphIntegration φ) (F : A.Carrier →* Matrix.symplecticGroup ι ℝ),
      (∀ x, (F x : M) = (A.targetHom x : M)) →
      Continuous F ∧ F.ker ≤ Subgroup.center A.Carrier := by
  intro φ A F hF
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  have hφ : Function.Injective φ :=
    unitsLieAlgebraEquiv.symm.injective.comp (Subtype.val_injective.comp d.injective)
  have hd : Function.Injective (homLieDifferential (I := Iₐ) (J := Iₘ) A.targetHom) := by
    intro x y hxy
    rw [A.differential_relation, A.differential_relation] at hxy
    exact A.sourceDifferential_bijective.injective (hφ hxy)
  have hc := ker_le_center_of_injective_homLieDifferential A.targetHom A.contMDiff_targetHom hd
  constructor
  · apply continuous_induced_rng.mpr
    change Continuous (fun x ↦ (F x : M))
    rw [show (fun x ↦ (F x : M)) = (fun x ↦ (A.targetHom x : M)) from funext hF]
    have h : ContMDiff Iₐ Iₘ ∞ (fun x ↦ (A.targetHom x : M)) :=
      Units.contMDiff_val.comp A.contMDiff_targetHom
    exact h.continuous
  · intro x hx
    apply hc
    change A.targetHom x = 1
    apply Units.ext
    rw [← hF, show F x = 1 from hx]
    rfl

end Langlands.RealCoveringGroups
