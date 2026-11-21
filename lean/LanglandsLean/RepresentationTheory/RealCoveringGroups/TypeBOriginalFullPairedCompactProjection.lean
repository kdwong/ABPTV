import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness

/-! The matrix projection on the full compact subgroup of the
connected split group of type B. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "I" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "Gℝ" => (Sℝ ⟶ G.X)
local notation "𝔤" => GroupLieAlgebra (I G) Gℝ

private local instance : IsTopologicalGroup Gℝ := topologicalGroup_of_lieGroup (I G) ∞
private local instance : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6500000 in
/-- The original connected group admits the paired matrix realization
on its entire real group and the associated covering map on its entire
compact subgroup. Both identify the prescribed split Cartan. -/
theorem exists_typeB_original_full_paired_compact_projection
    [ConnectedSpace Gℝ] [IsKilling ℝ 𝔤]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut Gℝ) (hθ : ∀ g, θ g = g ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (I G) (I G) ∞ θ) (hi : ContMDiff (I G) (I G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [ConnectedSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (I G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {n : ℕ} (hn : 0 < n) (e₀ : typeB (Fin n) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ H : a, mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤)) :
    let J := Fin n
    let U := Unit ⊕ J
    let M := Matrix (U ⊕ J) (U ⊕ J) ℝ
    let B := indefiniteDiagonal U J ℝ
    let e : J ↪ U := Function.Embedding.inr
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* Gℝ := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    (LieGroups.homLieDifferential («I» := I T) (J := I G) t).toLinearMap.range = a.toSubmodule →
    ∃ (f : Gℝ →* Mˣ) (hf : ContMDiff (I G) 𝓘(ℝ, M) ∞ f)
      (d : 𝔤 ≃ₗ⁅ℝ⁆ so' U J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
      (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
      (c : K →* (Matrix.specialOrthogonalGroup U ℝ × Matrix.specialOrthogonalGroup J ℝ)),
      (∀ g, (f g : M)ᵀ * B * (f g : M) = B ∧ (f g : M).det = 1) ∧
      (∀ X, matrixGroupLieDifferential f hf X = (d X : M)) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x H))
          (orthogonalProductSplitDiagonal e (x H))ᵀ 0) ∧
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H)))) ∧
      Function.Surjective c ∧ IsCoveringMap (c : K → _) ∧
      (∀ k : K, (f k.val : M) = orthogonalProductBlockMatrix (c k)) ∧
      (∀ g : Gℝ, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices e) ∧
      ∀ b : J → ℝ, ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal e b := by
  classical
  intro J U M B e K A T _ _ _ t ht
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
  let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
  let : LocallyConnectedSpace Gℝ := ChartedSpace.locallyConnectedSpace (E G) _
  let H := Subgroup.connectedComponentOfOne Gℝ
  let K₀ := Subgroup.connectedComponentOfOne K
  let : Fact (IsOpen (H : Set Gℝ)) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
  obtain ⟨f₀, hf₀, d, x, u, hform, hdiff, hθd, hx, hu⟩ :=
    exists_typeBMatrixHom_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi hn e₀ a ha
  obtain ⟨j, c₀, _, _, hj, hloc, hcs, _, hblock, hA, hdir, _, _⟩ :=
    exists_typeBCompactWeylEquiv_on_originalIdentityComponent G θ hs hi hK P hP hT
      hn a ht f₀ hf₀ d x hform hdiff hθd hx
  let g₀ : Gℝ →* H := (MonoidHom.id Gℝ).codRestrict H (by
    intro g
    change g ∈ connectedComponent (1 : Gℝ)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial)
  let k₀ : K →* K₀ := (MonoidHom.id K).codRestrict K₀ (by
    intro k
    change k ∈ connectedComponent (1 : K)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial)
  have hg : Continuous g₀ := continuous_id.subtype_mk _
  have hk : Continuous k₀ := continuous_id.subtype_mk _
  have hgs : ContMDiff (I G) (I G) ∞ g₀ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom g₀ hg
  let fe := f₀.comp g₀
  have hfe : ContMDiff (I G) 𝓘(ℝ, M) ∞ fe := hf₀.comp hgs
  let c := c₀.comp k₀
  have hks : Function.Surjective k₀ := fun x ↦ ⟨x.val, Subtype.ext rfl⟩
  let hke : K ≃ₜ* K₀ :=
    ⟨{ toFun := k₀
       invFun := Subtype.val
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ Subtype.ext rfl
       map_mul' := map_mul k₀ }, hk, continuous_subtype_val⟩
  have hkLoc : IsLocalHomeomorph (k₀ : K → K₀) := by
    change IsLocalHomeomorph (hke.toHomeomorph : K → K₀)
    exact hke.toHomeomorph.isLocalHomeomorph
  have hc' : IsCoveringMap (c : K → _) := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph c
    (hloc.isLocalHomeomorph.comp hkLoc) (hcs.comp hks)
  have hg' (g : Gℝ) : (g₀ g).val = g := rfl
  have hj' : H.subtype.comp g₀ = MonoidHom.id Gℝ := MonoidHom.ext hg'
  have hsub : ContMDiff (I G) (I G) ∞ H.subtype :=
    (TauCeti.isLocalDiffeomorph_subtype_val
      (U := (⟨(H : Set Gℝ), isOpen_connectedComponent⟩ : TopologicalSpace.Opens Gℝ))).contMDiff
  have hchain (X : 𝔤) :
      LieGroups.homLieDifferential («I» := I G) (J := I G) H.subtype
        (LieGroups.homLieDifferential («I» := I G) (J := I G) g₀ X) = X := by
    have h := DFunLike.congr_fun (LieGroups.homLieDifferential_comp g₀ H.subtype hgs hsub) X
    rw [hj', LieGroups.homLieDifferential_id, ContinuousLinearMap.id_apply] at h
    exact h.symm
  have hfg (X : 𝔤) : matrixGroupLieDifferential fe hfe X = (d X : M) := by
    let m : H → M := fun g ↦ (f₀ g : M)
    have hm : ContMDiff (I G) 𝓘(ℝ, M) ∞ m := Units.contMDiff_val.comp hf₀
    rw [matrixGroupLieDifferential_apply fe hfe]
    change mfderiv (I G) 𝓘(ℝ, M) (m ∘ g₀) 1 X = _
    rw [mfderiv_comp_apply_of_eq (x := (1 : Gℝ)) (f := g₀) (g := m)
      (hm.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp)) (map_one g₀)]
    change mfderiv (I G) 𝓘(ℝ, M) m 1
      (LieGroups.homLieDifferential («I» := I G) (J := I G) g₀ X) = _
    rw [← matrixGroupLieDifferential_apply f₀ hf₀, hdiff, hchain]
  refine ⟨fe, hfe, d, x, u, c, fun g ↦ hform (g₀ g), hfg, hθd, hx, hu,
    hcs.comp hks, hc', ?_, fun g ↦ hA (g₀ g), ?_⟩
  · intro k
    have hjk : j (k₀ k) = g₀ k.val := Subtype.ext (hj (k₀ k))
    exact (congrArg (fun g ↦ (f₀ g : M)) hjk).symm.trans (hblock (k₀ k))
  · intro b
    obtain ⟨y, hy⟩ := hdir b
    exact ⟨⟨y.val.val, y.property⟩, (congrArg (fun g ↦ (f₀ g : M).toBlocks₁₂)
      (Subtype.ext rfl)).trans hy⟩

end Langlands.RealCoveringGroups
