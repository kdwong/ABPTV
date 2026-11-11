import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Algebra.Lie.BaseChange

/-!
# A common complex Lie algebra for open subgroup restriction

The differential of the original inclusion identifies the real Lie algebras.
Its complexification identifies their brackets. The inverse identification
expresses the restricted differentiated action as an action of the original
ambient complex Lie algebra.
-/

noncomputable section

open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  (S : Subgroup G) [hS : Fact (IsOpen (S : Set G))]

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- Complexifying the original inclusion differential gives a Lie algebra
isomorphism from the open subgroup to the ambient group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_lieEquiv_complexified_openSubgroup :
    ∃ e : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
      ∀ X, e X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X := by
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), hS.out⟩
  have hi : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  let d := LieGroups.homLieHom (I := I) (J := I) S.subtype hi
  let e := LieEquiv.ofBijective d (bijective_homLieDifferential_openSubgroup I S)
  let c : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    { e.toLinearEquiv.baseChange ℝ ℂ _ _ with
      map_lie' := (LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) d).map_lie' }
  refine ⟨c, ?_⟩
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a X => rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The real inclusion differential and its actual complexification are
simultaneously isomorphisms, with the prescribed formula on pure tensors.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_real_complex_lieEquiv_openSubgroup :
    ∃ (r : GroupLieAlgebra I S ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
      (c : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G)),
      (∀ X, r X = LieGroups.homLieDifferential (I := I) (J := I) S.subtype X) ∧
      (∀ X, c X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X := by
  let O : TopologicalSpace.Opens G := ⟨(S : Set G), hS.out⟩
  have hi : ContMDiff I I ∞ (S.subtype : S → G) := contMDiff_subtype_val (U := O)
  let d := LieGroups.homLieHom (I := I) (J := I) S.subtype hi
  let r := LieEquiv.ofBijective d (bijective_homLieDifferential_openSubgroup I S)
  obtain ⟨c, hc⟩ := exists_lieEquiv_complexified_openSubgroup I S
  refine ⟨r, c, (fun _ ↦ rfl), hc, ?_⟩
  intro z X
  rw [hc]
  rfl

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the normalized principal series intertwines the compact
action and the original ambient complex Lie algebra action, using the inverse
of the complexified inclusion differential on the restricted representation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_normalizedPrincipalSeries_commonLieAlgebra
    {V A M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup A] [Module ℝ A] [Group M]
    (B K : Subgroup G) [CompactSpace K]
    (hBS : ∀ g : G, ∃ b : B, ∃ s : S, (b : G) * (s : G) = g)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hδ : ∀ x : B.comap S.subtype, δ (m (S.subtype.subgroupComap B x)) = 1) :
    let D := B.comap S.subtype
    let L := S.comap K.subtype
    let i := K.subtype.subgroupComap S
    let b := S.subtype.subgroupComap B
    let σ₀ := normalizedInducingRepresentation (m.comp b) (logA.comp b)
      (Representation.trivial ℂ M V) positiveRoots ν
    let F₀ := smoothFiniteCoinducedSubrepresentation I i D.subtype σ₀
    let P := normalizedPrincipalSeries I B K m logA δ positiveRoots ν
    ∃ eLie : (ℂ ⊗[ℝ] GroupLieAlgebra I S) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
      (∀ X, eLie X = TensorProduct.map LinearMap.id
        (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap X) ∧
      ∃ e : Representation.Equiv (P.toRepresentation.comp L.subtype) F₀.toRepresentation,
        (∀ f s, (e f).val.val s = f.val.val (s : G)) ∧
        ∀ (Z : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
          e (normalizedPrincipalSeriesLieAction I B K m logA δ positiveRoots ν Z f) =
            differentiatedInducedAction (I := I) i D.subtype σ₀ (eLie.symm Z) (e f) := by
  obtain ⟨eLie, heLie⟩ := exists_lieEquiv_complexified_openSubgroup I S
  obtain ⟨e, he, hLie⟩ := exists_equiv_normalizedPrincipalSeries_openSubgroup I B K S
    hBS m logA δ positiveRoots ν hδ
  refine ⟨eLie, heLie, e, he, ?_⟩
  intro Z f
  have hZ : TensorProduct.map LinearMap.id
      (LieGroups.homLieDifferential (I := I) (J := I) S.subtype).toLinearMap
        (eLie.symm Z) = Z := (heLie _).symm.trans (eLie.apply_symm_apply Z)
  simpa only [hZ] using hLie (eLie.symm Z) f

end Langlands.RealCoveringGroups
