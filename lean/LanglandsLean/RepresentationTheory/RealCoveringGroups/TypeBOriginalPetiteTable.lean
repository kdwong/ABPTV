import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential

/-! # The compact comparison for the odd spin spherical petite table -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Matrix LieAlgebra LieAlgebra.Orthogonal
open Langlands.AlgebraicGeometry Langlands.Tori
open LieGroups LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)
local notation "Lie[" G "]" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ Grp.X G)
local notation "𝔬[" L "]" => LieSubalgebra.toSubmodule (so L ℝ)
local notation "SO[" L "]" => (Matrix.specialOrthogonalGroup L ℝ : Type)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local instance typeBOriginalTableTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) := topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeBOriginalTableLieFinite : FiniteDimensional ℝ Lie[G] := inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6600000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The original compact group and prescribed split Cartan in connected
split type B admit a common matrix comparison for the three table rows.
The differential sends the normalized generators to the standard
paired-plane or doubled-plane generators, up to sign.

Blueprint: unitary_shimura.type_b_petite_table
-/
theorem exists_typeBOriginal_petiteTable_projection
    [IsKilling ℝ Lie[G]] [ConnectedSpace (Sℝ ⟶ G.X)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {r : ℕ} (hRank : 0 < r) (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let t : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let A := subgroupSchemePoints G P Sℝ
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G) t).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K)
          (hr : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V))
            K.subtype (φ α) (rot α)),
          let J := Fin r
          let U := Unit ⊕ J
          let B := Matrix (U ⊕ J) (U ⊕ J) ℝ
          let ed : J ↪ U := Function.Embedding.inr
          let Iₘ := ModelWithCorners.prod 𝓘(ℝ, ↥𝔬[U]) 𝓘(ℝ, ↥𝔬[J])
          let Z := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hr α).2.1
          let U₀ := if r = 1 then Fin 0 else Unit ⊕ Fin (r-2)
          let : Fintype U₀ := by
            dsimp only [U₀]
            split <;> infer_instance
          let : DecidableEq U₀ := by
            dsimp only [U₀]
            split <;> infer_instance
          Finite ↥(A ⊓ K) ∧
          ∃ (f : (Sℝ ⟶ G.X) →* Bˣ) (c : K →* (SO[U] × SO[J])),
            (∀ g, g ∈ A ↔ (f g : B) ∈ orthogonalSplitCartanMatrices ed) ∧
            (∀ x : J → ℝ, ∃ g : A, (f g.val : B).toBlocks₁₂ =
              orthogonalProductSplitDiagonal ed x) ∧
            Function.Surjective c ∧ IsLocalDiffeomorph 𝓘(ℝ, V) Iₘ ∞ c ∧
            (∀ k : K, (f k.val : B) = orthogonalProductBlockMatrix (c k)) ∧
            IsStandardOrthogonalGeneratorFamily (U := U₀) (V := Fin (r-2))
              (fun α ↦ homLieDifferential (I := 𝓘(ℝ, V)) (J := Iₘ) c (Z α)) := by
  classical
  intro T _ _ _ t K A a _ _ ht ha φ hφ rot hr J U B ed Iₘ Z U₀ _ _
  let Iₖ := 𝓘(ℝ, V)
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup Iₖ ∞
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  let : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
  let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
  let K₀ := Subgroup.connectedComponentOfOne K
  let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
  let : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
  let : IsKilling ℝ (typeB J ℝ) := isKilling_of_equiv e₀.symm
  have hCmem (g : Sℝ ⟶ G.X) : g ∈ C := by
    change g ∈ connectedComponent (1 : Sℝ ⟶ G.X)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec R) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  have hKmem (k : K) : k ∈ K₀ :=
    ((cartanFixedSubgroup_connectedComponent_of_compact_realForm G ϑ hϑ θ hθ hc).2 k).mp
      (hCmem k.val)
  let cLift : (Sℝ ⟶ G.X) →* C := (MonoidHom.id _).codRestrict C hCmem
  let kLift : K →* K₀ := (MonoidHom.id _).codRestrict K₀ hKmem
  have hkSurj : Function.Surjective kLift := fun k ↦ ⟨k.val, Subtype.ext rfl⟩
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  let Oₖ : TopologicalSpace.Opens K := ⟨(K₀ : Set _), isOpen_connectedComponent⟩
  have hC : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  have hCsurj : Function.Surjective (homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype) :=
    (hC.mfderivToContinuousLinearEquiv (by simp) 1).surjective
  have hKs : ContMDiff Iₖ Iₖ ∞ kLift :=
    (ContMDiff.subtypeVal_comp_iff Oₖ _).mp (by
      change ContMDiff Iₖ Iₖ ∞ (id : K → K)
      exact contMDiff_id)
  let kEquiv := MulEquiv.ofBijective kLift ⟨fun _ _ h ↦ congrArg Subtype.val h, hkSurj⟩
  have hKsi : ContMDiff Iₖ Iₖ ∞ kEquiv.symm :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := Oₖ) (I := Iₖ) (n := ∞)).contMDiff.congr (fun k ↦
      (congrArg Subtype.val (kEquiv.apply_symm_apply k)))
  let kDiff : K ≃ₘ⟮Iₖ,Iₖ⟯ K₀ :=
    { kEquiv.toEquiv with contMDiff_toFun := hKs, contMDiff_invFun := hKsi }
  obtain ⟨f, hf, d, x, u, hform, hd, hneg, hx, hu⟩ :=
    exists_typeBMatrixHom_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi
      hRank e₀ a ha
  obtain ⟨j, c, hji, hjs, hj, hcl, hcs, hck, hblock, hmem, hdir, _, _⟩ :=
    exists_typeBCompactWeylEquiv_on_originalIdentityComponent G θ hs hi hK P hP hT
      hRank a ht f hf d x hform hd hneg hx
  let F := f.comp cLift
  let π := c.comp kLift
  have hπ : IsLocalDiffeomorph Iₖ Iₘ ∞ π := by
    intro k
    exact IsLocalDiffeomorphAt.comp (hf := kDiff.isLocalDiffeomorph k) (hg := hcl (kLift k))
  have hblock' (k : K) : (F k.val : B) = orthogonalProductBlockMatrix (π k) := by
    change (f (cLift k.val) : B) = orthogonalProductBlockMatrix (c (kLift k))
    rw [show cLift k.val = j (kLift k) from Subtype.ext (hj (kLift k)).symm]
    exact hblock (kLift k)
  refine ⟨(compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP hT K).1,
    F, π, fun g ↦ hmem (cLift g), ?_, hcs.comp hkSurj, hπ, hblock', ?_⟩
  · intro y
    obtain ⟨g, hg⟩ := hdir y
    exact ⟨⟨g.val.val,g.property⟩, hg⟩
  let projected : a.root → ℝ → SO[U] × SO[J] := fun α t ↦ π (rot α t)
  have hγ₀ (α : a.root) : projected α 0 = 1 := by simp [projected, (hr α).2.1]
  have he (α : a.root) : homLieDifferential (I := Iₖ) (J := Iₘ) π (Z α) =
      rootCompactGenerator (projected α) (hγ₀ α) :=
    (rootCompactGenerator_comp_monoidHom π hπ.contMDiff (rot α) (hr α).1 (hr α).2.1).symm
  rw [funext he]
  by_cases hOne : r = 1
  · subst r
    change IsStandardOrthogonalGeneratorFamily (U := Fin 0) (V := Fin 0)
      (fun α ↦ rootCompactGenerator (projected α) (hγ₀ α))
    exact isStandardOrthogonalGeneratorFamily_of_curves projected hγ₀ (fun α ↦ Or.inr
      ((hr α).typeB_rankOne_compactCurve_eq_standard a θ hs hi ha α (hφ α)
        d hneg x hx u hu C.subtype hC.contMDiff Subtype.val_injective hCsurj f hf hd
        (fun t ↦ j (kLift (rot α t))) (fun _ ↦ hj _) (projected α) (fun _ ↦ hblock _)))
  · obtain ⟨n, rfl⟩ : ∃ n, r = n+2 := ⟨r-2, by omega⟩
    change IsStandardOrthogonalGeneratorFamily (U := Unit ⊕ Fin n) (V := Fin n)
      (fun α ↦ rootCompactGenerator (projected α) (hγ₀ α))
    let q₀ : Fin 2 ⊕ Fin n ≃ J := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
    exact isStandardOrthogonalGeneratorFamily_of_curves projected hγ₀ (fun α ↦
      (hr α).typeB_compactCurve_eq_standard a θ hs hi ha α (hφ α)
        d hneg x hx u hu q₀ C.subtype hC.contMDiff Subtype.val_injective hCsurj f hf hd
        (fun t ↦ j (kLift (rot α t))) (fun _ ↦ hj _) (projected α) (fun _ ↦ hblock _))

end Langlands.RealCoveringGroups
