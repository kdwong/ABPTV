import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOrthogonalSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalGraphCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalPetiteTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness

/-! # Spherical petite types on the original compact identity component in type D -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule LieGroups Matrix
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2
  originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing
  openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Iₐ" G:arg => 𝓘(ℝ, E G)
local notation "Lie[" G "]" => GroupLieAlgebra (Iₐ G) (Sℝ ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local instance typeDSphericalGraphTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeDSphericalGraphFiniteDimensional : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))
local instance (priority := 2000) typeDSphericalGraphMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The spherical petite classification on the compact identity component
of the original split type D group of rank at least four, with the prescribed
Weyl classes for the quarter rotations.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDOriginalIdentity_sphericalPetite_with_quarter_turns
    [IsKilling ℝ Lie[G]] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Iₐ G) (Iₐ G) ∞ θ) (hi : ContMDiff (Iₐ G) (Iₐ G) ∞ θ.symm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, V) ∞ (cartanFixedSubgroup θ)] [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff 𝓘(ℝ, V) (Iₐ G) ∞ (cartanFixedSubgroup θ).subtype)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    {n : ℕ} (hn : 4 ≤ n + 2) (e₀ : LieAlgebra.Orthogonal.typeD (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let jT : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
    let K₁ := Subgroup.connectedComponentOfOne K
    let A := subgroupSchemePoints G P Sℝ
    let B := A.comap C.subtype
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G) jT).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      (∀ X Y : a, ⁅(X : Lie[G]), (Y : Lie[G])⁆ = 0) →
      (∀ k : K, (k : Sℝ ⟶ G.X) ∈ connectedComponent 1 ↔ k ∈ connectedComponent (1 : K)) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K),
          (∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)) →
          ∃ j : K₁ →* C,
            let K₀ := j.range
            let N₀ := K₀ ⊓ Subgroup.normalizer (B : Set C)
            let Q := IsKilling.rootSystem a
            ∃ c₀ : ChartedSpace V K₀,
              let := c₀
              (∀ k : K₁, (j k).val = k.val.val) ∧
              ∃ (hLie₀ : LieGroup 𝓘(ℝ, V) ∞ K₀) (hComp₀ : CompactSpace K₀),
                let := hLie₀
                let := hComp₀
                ∃ (β : a.root → ℝ → K₀) (hβ₀ : ∀ α, β α 0 = 1)
                  (b : Q.Base) (w : N₀ ⧸ B.subgroupOf N₀ ≃* Q.weylGroup),
                  (∀ α t, (β α t).val.val = (rot α t).val) ∧
                  (∃ v : a.root → N₀,
                    (∀ α, (v α).val.val = (rot α (Real.pi / 2)).val) ∧
                    (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α)) ∧
                  SphericalPetiteClassification Q b B K₀
                    (fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (β α) (hβ₀ α)) w := by
  classical
  intro T _ _ _ jT K _ C K₁ A B a _ _ ht ha hab hcomponent φ hφ rot hrot
  let Iₖ := 𝓘(ℝ, V)
  let J := Fin (n + 2)
  let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
  let emb := Function.Embedding.refl J
  let Vₘ := ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule
  let Iₘ := ModelWithCorners.prod 𝓘(ℝ, Vₘ) 𝓘(ℝ, Vₘ)
  let : IsKilling ℝ (LieAlgebra.Orthogonal.typeD J ℝ) := isKilling_of_equiv e₀.symm
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let j : K₁ →* C := (K.subtype.comp K₁.subtype).codRestrict C
    (fun k ↦ (hcomponent k.val).mpr k.property)
  let K₀ := K.comap C.subtype
  have hK₀ : j.range = K₀ := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact k.val.property
    · intro hx
      let k : K := ⟨x.val, hx⟩
      exact ⟨⟨k, (hcomponent k).mp x.property⟩, Subtype.ext rfl⟩
  let : Finite ↥(A ⊓ K) := (compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP hT K).1
  obtain ⟨d, d₀, x, u, _, hθd, hCoords, hRoots, S, hp, hps, hpc, hpk, hFc, hForm, hDiff, hExp⟩ :=
    exists_typeDMatrixGraph_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi
      (by omega : 2 ≤ n + 2) e₀ a ha
  let p := S.sourceHom
  let F := S.targetHom
  let L := K₀.comap p
  let graphHom := unitsLieAlgebraEquiv.symm.toLieHom.comp
    ((LieAlgebra.Orthogonal.so' J J ℝ).incl.comp d₀.toLieHom)
  let W := lieSubalgebraModelSubmodule (lieHomomorphismGraph graphHom)
  let Iₑ := 𝓘(ℝ, W)
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : IsTopologicalGroup S.Carrier := topologicalGroup_of_lieGroup Iₑ ∞
  let := hpk
  let pFull := C.subtype.comp p
  let O : TopologicalSpace.Opens (Sℝ ⟶ G.X) := ⟨(C : Set _), isOpen_connectedComponent⟩
  have hCloc : IsLocalDiffeomorph (Iₐ G) (Iₐ G) ∞ (C.subtype : C → (Sℝ ⟶ G.X)) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := O)
  have hpFull : ContMDiff Iₑ (Iₐ G) ∞ pFull := hCloc.contMDiff.comp S.contMDiff_sourceHom
  have hdFull (Y : GroupLieAlgebra Iₑ S.Carrier) :
      homLieDifferential (I := Iₑ) (J := Iₐ G) pFull Y =
        homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype
          (homLieDifferential (I := Iₑ) (J := Iₐ G) p Y) := by
    rw [homLieDifferential_comp p C.subtype S.contMDiff_sourceHom hCloc.contMDiff]
    rfl
  have hdFullBij : Function.Bijective (homLieDifferential (I := Iₑ) (J := Iₐ G) pFull) := by
    rw [show (homLieDifferential (I := Iₑ) (J := Iₐ G) pFull : _ → _) =
      (homLieDifferential (I := Iₐ G) (J := Iₐ G) C.subtype) ∘
        (homLieDifferential (I := Iₑ) (J := Iₐ G) p) from funext hdFull]
    exact (hCloc.mfderivToContinuousLinearEquiv (by simp) 1).bijective.comp
      S.sourceDifferential_bijective
  have hD (Y : GroupLieAlgebra Iₑ S.Carrier) :
      matrixGroupLieDifferential F S.contMDiff_targetHom Y =
        (d (homLieDifferential (I := Iₑ) (J := Iₐ G) pFull Y) : M) := by
    rw [hdFull]
    exact hDiff Y
  let : Finite pFull.ker := (MonoidHom.ker_comp_of_injective p C.subtype Subtype.val_injective).symm ▸ hpk
  let : Subsingleton {j : J // j ∉ Set.range emb} :=
    ⟨fun j _ ↦ False.elim (j.property ⟨j.val, rfl⟩)⟩
  let Agraph := B.comap p
  obtain ⟨hmem, hdir⟩ := originalSplitTorus_orthogonal_preimage_and_directions G P hP hT
    pFull hpFull hdFullBij emb d F S.contMDiff_targetHom (fun z ↦ (hForm z).1)
    (fun z ↦ (hForm z).2) hD a ht x hCoords
  have hmem' (z : S.Carrier) : z ∈ Agraph ↔ (F z : M) ∈ orthogonalSplitCartanMatrices emb :=
    hmem z
  have hdir' (b : J → ℝ) : ∃ z : Agraph,
      (F z.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal emb b := hdir b
  have hkerA : F.ker ≤ Agraph := by
    intro z hz
    apply (hmem' z).mpr
    rw [show F z = 1 from hz]
    simpa using (hmem' 1).mp Agraph.one_mem
  have hSize : 2 < Fintype.card (J ⊕ J) := by
    simp only [Fintype.card_sum, J, Fintype.card_fin]
    omega
  have hImage : L.map F = (orthogonalProductBlockUnits (T := J) (J := J)).range :=
    orthogonalGraph_image_fixed_eq_compactProduct hSize pFull hpFull hdFullBij.surjective
      F S.contMDiff_targetHom (fun z ↦ (hForm z).1) (fun z ↦ (hForm z).2)
      d hD θ hs hi hθd (fun X ↦ by
        obtain ⟨Y, _, hY⟩ := hExp X
        refine ⟨lieGroupExp (I := Iₑ) Y, ?_, ?_⟩
        · simpa only [one_smul] using (hY 1).1
        · simpa only [one_smul] using (hY 1).2)
  have hCcl : IsClopen (C : Set (Sℝ ⟶ G.X)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨hComp₀, c₀, hLie₀⟩ :=
    exists_compactLieStructure_comap_subtype_of_clopen (V := V) K C hCcl
  let := hComp₀
  let := c₀
  let := hLie₀
  let incl (z : ↥(B ⊓ K₀)) : ↥(A ⊓ K) := ⟨z.val.val, z.property⟩
  let : Finite ↥(B ⊓ K₀) := Finite.of_injective incl fun z y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun v : ↥(A ⊓ K) ↦ v.val) h))
  obtain ⟨hCompL, sL, c, hLieL, hpLocal, hcLocal, hcs, hck, hblock⟩ :=
    exists_orthogonalGraphCompactComparison p hp hps B K₀ F S.contMDiff_targetHom.continuous
      hkerA hFc hImage
  let := hCompL
  let := sL
  let := hLieL
  let p₀ := p.subgroupComap K₀
  let : Finite ↥(Agraph ⊓ L) := by
    change Finite ↥(B.comap p ⊓ K₀.comap p)
    rw [← Subgroup.comap_inf]
    exact finite_comap_of_finite_ker p (B ⊓ K₀)
  choose Y hDY hY using fun α ↦ hExp (normalizedRootGenerator (φ α))
  have hrotExp (α : a.root) (t : ℝ) : lieGroupExp (I := Iₐ G)
      (t • normalizedRootGenerator (φ α)) = (rot α t).val := by
    have hrotSmooth : ContMDiff 𝓘(ℝ, ℝ) (Iₐ G) ∞ (fun s ↦ (rot α s).val) :=
      hK.comp (hrot α).1
    have he := oneParameter_eq_lieGroupExp hrotSmooth (by rw [(hrot α).2.1]; rfl)
      (fun s u ↦ (congrArg K.subtype ((hrot α).2.2.1 s u)).trans (map_mul K.subtype _ _)) t
    change K.subtype (rot α t) =
      lieGroupExp (I := Iₐ G)
        (t • mfderiv 𝓘(ℝ, ℝ) (Iₐ G) (fun s ↦ K.subtype (rot α s)) 0 1) at he
    rw [(hrot α).2.2.2] at he
    exact he.symm
  let ℓ (α : a.root) (t : ℝ) := lieGroupExp (I := Iₑ) (t • Y α)
  have hℓ (α : a.root) (t : ℝ) : (p (ℓ α t)).val = (rot α t).val :=
    (hY α t).1.trans (hrotExp α t)
  let liftedRotation (α : a.root) (t : ℝ) : L := ⟨ℓ α t, by
    change θ (p (ℓ α t)).val = (p (ℓ α t)).val
    rw [hℓ α t]
    exact (rot α t).property⟩
  have hγ₀ (α : a.root) : liftedRotation α 0 = 1 := Subtype.ext (by
    dsimp [liftedRotation, ℓ]
    rw [zero_smul, lieGroupExp_zero])
  let η (α : a.root) := c ∘ liftedRotation α
  have hη₀ (α : a.root) : η α 0 = 1 := by
    change c (liftedRotation α 0) = 1
    rw [hγ₀, map_one]
  have hηExp (α : a.root) (t : ℝ) : orthogonalProductBlockMatrix (η α t) =
      NormedSpace.exp (d (t • normalizedRootGenerator (φ α)) : M) := by
    change orthogonalProductBlockMatrix (c (liftedRotation α t)) = _
    rw [← hblock, (hY α t).2, map_smul]
    rfl
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv (0 : J) (1 : J) Fin.zero_ne_one
  obtain ⟨hPaired, hReference⟩ := typeD_projectedCurves_and_reference_planes
    K.subtype a θ hs hi ha φ hφ d hθd x hCoords u hRoots q₀ η hηExp
  have hηSmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (η α) := by
    obtain ⟨q, ε, _, horient⟩ := hPaired α
    rcases horient with h | h
    · rw [funext h]
      exact contMDiff_orthogonalPairedPlaneRotation q q ε
    · rw [funext h]
      exact (contMDiff_orthogonalPairedPlaneRotation q q ε).comp contMDiff_id.neg
  have hLiftSmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ (liftedRotation α) := by
    have hcont : Continuous (liftedRotation α) :=
      (contMDiff_lieGroupExp_smul (I := Iₑ) (Y α)).continuous.subtype_mk _
    intro t
    have hloc := hcLocal (liftedRotation α t)
    exact (hloc.localInverse_contMDiffAt.comp t (hηSmooth α).contMDiffAt).congr_of_eventuallyEq
      (hloc.localInverse_eventuallyEq_left.comp_tendsto (hcont.continuousAt (x := t))).symm
  let Q := IsKilling.rootSystem a
  obtain ⟨e, he, hRootsD⟩ := exists_rootSetD_of_typeD_pairedRootWeights a x u hRoots
  obtain ⟨b, idx, hCartan, hSimple⟩ :=
    exists_typeD_base_with_signed_reflections (P := Q) hn e hRootsD
  let Z (α : a.root) := rootCompactGenerator (I := Iₖ) (liftedRotation α) (hγ₀ α)
  let Zₘ (α : a.root) := rootCompactGenerator (I := Iₘ) (η α) (hη₀ α)
  have hZ : IsStandardOrthogonalGeneratorFamily (U := Fin (Fintype.card J - 2))
      (V := Fin (Fintype.card J - 2)) Zₘ := isStandardOrthogonalGeneratorFamily_of_curves η hη₀
    (fun α ↦ by
      obtain ⟨q, ε, hε, hq⟩ := hPaired α
      exact Or.inl ⟨q, q, ε, hε, hq⟩)
  have hRef (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ∃ α, Zₘ α = orthogonalPairedPlaneGenerator q₀ q₀ ε ∨
        Zₘ α = -orthogonalPairedPlaneGenerator q₀ q₀ ε := by
    obtain ⟨α, hα⟩ := hReference ε hε
    exact ⟨α, rootCompactGenerator_eq_or_neg_of_eq_or_reverse (η α)
      (orthogonalPairedPlaneRotation q₀ q₀ ε) (hη₀ α)
      (orthogonalPairedPlaneRotation_zero q₀ q₀ ε)
      (contMDiff_orthogonalPairedPlaneRotation q₀ q₀ ε) hα⟩
  obtain ⟨w', hw', hForward, hReverse⟩ := exists_typeD_compactSpherical_petite_iff_and_individual
    Q b hn idx hCartan Zₘ hZ q₀ q₀ hRef
  let wₘ := (typeD_splitWeylEquiv (J := J)).trans
    (evenSignedPermutationWeylEquiv_of_rootSetD Q e hRootsD)
  have hw (i : b.support) : wₘ ((typeD_splitWeylEquiv (J := J)).symm
      (typeDStandardSimpleReflection n (idx i))) = RootPairing.weylGroup.ofIdx Q i := by
    simpa only [wₘ, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] using hSimple i
  have hSame : w'.symm = wₘ.symm := by
    apply weylMulEquiv_eq_of_simple_reflections Q b
    intro i
    exact (w'.symm_apply_eq.mpr (hw' i).symm).trans (wₘ.symm_apply_eq.mpr (hw i).symm).symm
  have hSame' : w' = wₘ := congrArg MulEquiv.symm hSame
  rw [hSame'] at hForward hReverse
  have hDZₘ : (fun α ↦ homLieDifferential (I := Iₖ) (J := Iₘ) c (Z α)) = Zₘ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom c hcLocal.contMDiff
      (liftedRotation α) (hLiftSmooth α) (hγ₀ α)).symm
  obtain ⟨qₘ, hqₘ, hclasses, hindividual⟩ :=
    exists_orthogonalSphericalPetite_eq_and_individual_of_comparison
      (I := Iₖ) (I₀ := Iₘ) Q b Agraph L emb F hmem' hdir' c hcs hcLocal hck hblock
      (typeD_splitWeylAction (J := J)) (fun z ↦ typeD_splitWeylAction_mem_ker_iff_cartan z)
      wₘ Z
      (fun τ hτ hi hl hn ↦ hForward τ hτ hi (by rw [hDZₘ] at hl; exact hl) hn)
      (fun X _ _ ρ hi hp ↦ by
        let := hi
        rw [hDZₘ]
        exact (hReverse X ρ).mp hp)
  have hclass : SphericalPetiteClassification Q b Agraph L Z (qₘ.trans wₘ) :=
    ⟨hclasses, hindividual⟩
  obtain ⟨z, hz, hwz⟩ := exists_typeD_liftedQuarter_reflection_of_exponential
    K.subtype a θ hs hi ha φ hφ d x hCoords Agraph L F hmem' hdir' c hblock
    (fun α ↦ liftedRotation α (Real.pi / 2))
    (fun α ↦ by rw [map_smul]; exact (hY α (Real.pi / 2)).2)
    qₘ hqₘ e he hRootsD
  let β (α : a.root) := p₀ ∘ liftedRotation α
  have hβ₀ (α : a.root) : β α 0 = 1 := by
    change p₀ (liftedRotation α 0) = 1
    rw [hγ₀, map_one]
  let Z₀ (α : a.root) := rootCompactGenerator (I := Iₖ) (β α) (hβ₀ α)
  have hDZ₀ : (fun α ↦ homLieDifferential (I := Iₖ) (J := Iₖ) p₀ (Z α)) = Z₀ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom p₀ hpLocal.contMDiff
      (liftedRotation α) (hLiftSmooth α) (hγ₀ α)).symm
  have hBr : B ≤ p.range := MonoidHom.range_eq_top.mpr hps ▸ le_top
  obtain ⟨q, hq, hTransfer⟩ := exists_sphericalPetiteClassification_iff_of_central_image_eq
    Q b p B L K₀ hBr hpc (Subgroup.map_comap_eq_self_of_surjective hps K₀)
    p₀ (fun _ ↦ rfl) hpLocal Z
  have hClass₀ := (hTransfer (qₘ.trans wₘ)).mp hclass
  change SphericalPetiteClassification Q b B K₀ _ (q.symm.trans (qₘ.trans wₘ)) at hClass₀
  rw [hDZ₀] at hClass₀
  let N₀ := K₀ ⊓ Subgroup.normalizer (B : Set C)
  let quarter := Real.pi / 2
  have hnormal : Subgroup.normalizer (Agraph : Set S.Carrier) =
      (Subgroup.normalizer (B : Set C)).comap p :=
    (Subgroup.comap_normalizer_eq_of_le_range hBr).symm
  let v (α : a.root) : N₀ := ⟨(β α quarter).val, (β α quarter).property, by
    change (liftedRotation α quarter).val ∈ (Subgroup.normalizer (B : Set C)).comap p
    rw [← hnormal, ← hz α]
    exact (z α).property.2⟩
  have hwv (α : a.root) :
      (q.symm.trans (qₘ.trans wₘ)) (QuotientGroup.mk (v α)) =
        RootPairing.weylGroup.ofIdx Q α := by
    rw [MulEquiv.trans_apply, ← hq (z α) (v α) (congrArg p (hz α)), q.symm_apply_apply]
    exact hwz α
  refine ⟨j, ?_⟩
  dsimp only
  rw [hK₀]
  exact ⟨c₀, fun _ ↦ rfl, hLie₀, hComp₀, β, hβ₀, b, q.symm.trans (qₘ.trans wₘ), hℓ,
    ⟨v, fun α ↦ hℓ α quarter, hwv⟩, hClass₀⟩

end Langlands.RealCoveringGroups
