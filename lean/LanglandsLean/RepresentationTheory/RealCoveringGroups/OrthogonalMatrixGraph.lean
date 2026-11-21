import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalDiagonalLieCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential
import LieGroups.GraphIntegrationLocalDiffeomorph
import LieGroups.CoveringGroup

/-! # Integration of an orthogonal Lie realization on a connected covering group -/

noncomputable section

open Matrix LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [T2Space G] [ConnectedSpace G] [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "Iₘ" => 𝓘(ℝ, M)

local instance (priority := 2000) orthogonalMatrixGraphTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance orthogonalGraphMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance orthogonalGraphRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The connected graph of a prescribed orthogonal Lie equivalence covers
the original connected group and realizes the Lie equivalence by a
determinant-one homomorphism preserving the given nondegenerate form.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalMatrixGraph_of_lieEquiv
    (B : M) (hB : B.det ≠ 0)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra B) :
    let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp
      ((skewAdjointMatricesLieSubalgebra B).incl.comp d.toLieHom)
    ∃ A : LieHomomorphismGraphIntegration φ,
      let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
      let p := A.sourceHom
      let f := A.targetHom
      IsCoveringMap p ∧
        (∀ g : A.Carrier, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1) ∧
        ∀ X : GroupLieAlgebra Iₐ A.Carrier,
          matrixGroupLieDifferential f A.contMDiff_targetHom X =
            (d (homLieDifferential (I := Iₐ) (J := I) p X) : M) := by
  intro φ
  obtain ⟨A⟩ := nonempty_lieHomomorphismGraphIntegration φ
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup Iₐ ∞
  let : CompleteSpace (lieSubalgebraModelSubmodule (lieHomomorphismGraph φ)) :=
    FiniteDimensional.complete ℝ _
  have hrel (X : GroupLieAlgebra Iₐ A.Carrier) :
      matrixGroupLieDifferential A.targetHom A.contMDiff_targetHom X =
        (d (homLieDifferential (I := Iₐ) (J := I) A.sourceHom X) : M) := by
    change unitsLieAlgebraEquiv (homLieDifferential (I := Iₐ) (J := Iₘ) A.targetHom X) = _
    rw [A.differential_relation]
    exact unitsLieAlgebraEquiv.apply_symm_apply _
  refine ⟨A, isCoveringMap_hom_of_isLocalHomeomorph A.sourceHom
    A.isLocalDiffeomorph_sourceHom.isLocalHomeomorph A.sourceHom_surjective, ?_, hrel⟩
  apply matrixGroupHom_preserves_form_and_det_of_skewAdjoint
    A.targetHom A.contMDiff_targetHom B hB
  intro X
  rw [hrel]
  exact (d _).property

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- For a nondegenerate diagonal form in dimension at least three, the
connected orthogonal graph has finite central kernel. The target projection
injects the kernel into the two scalar matrices, and the source projection
is injective in odd dimension.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalMatrixGraph_of_diagonal_lieEquiv
    (hn : 2 < Fintype.card J) (s : J → ℝ) (hs : ∀ i, s i ≠ 0)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)) :
    let B := Matrix.diagonal s
    let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp
      ((skewAdjointMatricesLieSubalgebra B).incl.comp d.toLieHom)
    ∃ A : LieHomomorphismGraphIntegration φ,
      let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
      let p := A.sourceHom
      let f := A.targetHom
      IsCoveringMap p ∧ p.ker ≤ Subgroup.center A.Carrier ∧ Finite p.ker ∧
        (∀ k : p.ker, (f k.val : M) = 1 ∨ (f k.val : M) = -1) ∧
        (Odd (Fintype.card J) → Function.Injective p) ∧
        (∀ g : A.Carrier, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1) ∧
        ∀ X : GroupLieAlgebra Iₐ A.Carrier,
          matrixGroupLieDifferential f A.contMDiff_targetHom X =
            (d (homLieDifferential (I := Iₐ) (J := I) p X) : M) := by
  classical
  intro B φ
  have hB : B.det ≠ 0 := by
    change (Matrix.diagonal s).det ≠ 0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs i
  obtain ⟨A, hp, hf, hd⟩ := exists_orthogonalMatrixGraph_of_lieEquiv B hB d
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let : IsTopologicalGroup A.Carrier := topologicalGroup_of_lieGroup Iₐ ∞
  let p := A.sourceHom
  let f := A.targetHom
  let dp := homLieDifferential (I := Iₐ) (J := I) p
  have hcomm (k : p.ker) (X : M) (hX : X ∈ skewAdjointMatricesLieSubalgebra B) :
      Commute (f k.val : M) X := by
    obtain ⟨Y, hY⟩ := A.sourceDifferential_bijective.surjective (d.symm ⟨X, hX⟩)
    have hpker : p k.val = 1 := k.property
    have hAdj : lieAdjoint (I := Iₐ) k.val Y = Y := by
      apply A.sourceDifferential_bijective.injective
      change dp (lieAdjoint (I := Iₐ) k.val Y) = dp Y
      rw [homLieDifferential_adjoint p A.contMDiff_sourceHom, hpker, lieAdjoint_one]
      rfl
    have hTY : matrixGroupLieDifferential f A.contMDiff_targetHom Y = X := by
      rw [hd, hY, d.apply_symm_apply]
    have he : matrixGroupLieDifferential f A.contMDiff_targetHom
        (lieAdjoint (I := Iₐ) k.val Y) = X := by rw [hAdj, hTY]
    change unitsLieAlgebraEquiv
      (homLieDifferential (I := Iₐ) (J := Iₘ) f (lieAdjoint (I := Iₐ) k.val Y)) = X at he
    rw [homLieDifferential_adjoint f A.contMDiff_targetHom, unitsLieAlgebraEquiv_lieAdjoint] at he
    change (f k.val : M) * matrixGroupLieDifferential f A.contMDiff_targetHom Y *
      (↑((f k.val)⁻¹) : M) = X at he
    rw [hTY] at he
    have he' := congrArg (fun U : M ↦ U * (f k.val : M)) he
    rw [Matrix.mul_assoc ((f k.val : M) * X), Units.inv_mul, Matrix.mul_one] at he'
    exact he'
  have hscalar (k : p.ker) : (f k.val : M) = 1 ∨ (f k.val : M) = -1 :=
    eq_one_or_neg_one_of_commutes_skewAdjoint_diagonal hn s hs _ (hcomm k) (hf k.val).1
  have hfi {a b : A.Carrier} (hpab : p a = p b) (hfab : (f a : M) = (f b : M)) :
      a = b := by
    apply A.presentation.injective
    exact Prod.ext hpab (Units.ext hfab)
  let v : p.ker → {m : M // m ∈ ({1, -1} : Finset M)} :=
    fun k ↦ ⟨f k.val, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hscalar k⟩
  have hvi : Function.Injective v := fun a b hab ↦ Subtype.ext
    (hfi (a.property.trans b.property.symm) (congrArg Subtype.val hab))
  refine ⟨A, hp, ker_le_center_of_isCoveringMap p hp, Finite.of_injective v hvi,
    hscalar, ?_, hf, hd⟩
  intro hodd
  apply (p.ker_eq_bot_iff).mp
  apply p.ker.eq_bot_iff_forall.mpr
  intro k hk
  apply hfi (hk.trans (map_one p).symm)
  rw [map_one, Units.val_one]
  rcases hscalar ⟨k, hk⟩ with h | h
  · exact h
  · exfalso
    have hdet := (hf k).2
    rw [h, Matrix.det_neg, Matrix.det_one, mul_one, hodd.neg_one_pow] at hdet
    norm_num at hdet

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A prescribed Lie equivalence with an odd-dimensional diagonal
orthogonal Lie algebra is realized by a smooth determinant-one
matrix homomorphism on the original connected group.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalMatrixHom_of_odd_diagonal_lieEquiv
    (hn : 2 < Fintype.card J) (hodd : Odd (Fintype.card J))
    (s : J → ℝ) (hs : ∀ i, s i ≠ 0)
    (d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)) :
    ∃ (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f),
      (∀ g : G, (f g : M)ᵀ * Matrix.diagonal s * (f g : M) = Matrix.diagonal s ∧
        (f g : M).det = 1) ∧
      ∀ X, matrixGroupLieDifferential f hf X = (d X : M) := by
  obtain ⟨A, _, _, _, _, hinj, hform, hrel⟩ :=
    exists_orthogonalMatrixGraph_of_diagonal_lieEquiv hn s hs d
  let φ := unitsLieAlgebraEquiv.symm.toLieHom.comp
    ((skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)).incl.comp d.toLieHom)
  let Iₐ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph φ))
  let p := A.sourceHom
  have hbij : Function.Bijective p := ⟨hinj hodd, A.sourceHom_surjective⟩
  let D := A.isLocalDiffeomorph_sourceHom.diffeomorphOfBijective hbij
  let e : A.Carrier ≃* G := MulEquiv.ofBijective p hbij
  have hi : ContMDiff I Iₐ ∞ e.symm := by
    have he : (fun x ↦ e.symm x) = D.symm := by
      funext x
      apply hbij.injective
      exact (e.apply_symm_apply x).trans (D.apply_symm_apply x).symm
    change ContMDiff I Iₐ ∞ (fun x ↦ e.symm x)
    rw [he]
    exact D.contMDiff_invFun
  let f := A.targetHom.comp e.symm.toMonoidHom
  have hf : ContMDiff I Iₘ ∞ f := A.contMDiff_targetHom.comp hi
  refine ⟨f, hf, fun g ↦ hform (e.symm g), ?_⟩
  intro X
  change unitsLieAlgebraEquiv (homLieDifferential (I := I) (J := Iₘ) f X) = _
  rw [show f = A.targetHom.comp e.symm.toMonoidHom from rfl,
    homLieDifferential_comp e.symm.toMonoidHom A.targetHom hi A.contMDiff_targetHom,
    ContinuousLinearMap.comp_apply]
  change matrixGroupLieDifferential A.targetHom A.contMDiff_targetHom
    (homLieDifferential (I := I) (J := Iₐ) e.symm.toMonoidHom X) = _
  rw [hrel]
  have he := congrArg (fun T : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G ↦ T X)
    (homLieDifferential_symm_comp (I := I) (J := Iₐ) e.symm hi A.contMDiff_sourceHom)
  change homLieDifferential (I := Iₐ) (J := I) A.sourceHom
    (homLieDifferential (I := I) (J := Iₐ) e.symm.toMonoidHom X) = X at he
  rw [he]

end Langlands.RealCoveringGroups
