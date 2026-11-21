import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalMatrixGraph
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFourTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalOrthogonalSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalGraphCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential

/-! # The spherical multiplicities of the original connected split type D group -/

noncomputable section

local instance (priority := 25) typeDOriginalTableFourModuleReal {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) typeDOriginalTableFourScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

open Representation AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule LieGroups Matrix Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

/-- An equivalence of two pullbacks along isomorphisms is an equivalence
after identifying their groups by the composite isomorphism. -/
private def representationEquiv_of_common_quotient
    {H G₁ G₂ X Y : Type} [Group H] [Group G₁] [Group G₂]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (p : H ≃* G₁) (q : H ≃* G₂)
    (ρ : Representation ℂ G₁ X) (τ : Representation ℂ G₂ Y)
    (e : Representation.Equiv (ρ.comp p.toMonoidHom) (τ.comp q.toMonoidHom)) :
    Representation.Equiv ρ (τ.comp (p.symm.trans q).toMonoidHom) :=
  Representation.Equiv.mk e.toLinearEquiv (fun x ↦ by
    have h := e.isIntertwining' (p.symm x)
    change e.toLinearMap.comp (ρ (p (p.symm x))) =
      (τ (q (p.symm x))).comp e.toLinearMap at h
    rw [p.apply_symm_apply] at h
    exact h)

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

local instance typeDTableFourOriginalTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeDTableFourOriginalFiniteDimensional : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))
local instance (priority := 2000) typeDTableFourOriginalMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Each rotation is a coordinate-plane rotation in both orthogonal factors,
with the same plane and with parameters agreeing up to sign. -/
private abbrev IsTypeDPairedRotationFamily {j : ℕ} {Λ : Type}
    (rot : Λ → ℝ → (↥(Matrix.specialOrthogonalGroup (Fin j) ℝ) ×
      ↥(Matrix.specialOrthogonalGroup (Fin j) ℝ))) : Prop :=
  ∀ α, ∃ (e : (Fin 2 ⊕ Fin (Fintype.card (Fin j) - 2)) ≃ Fin j) (d : ℝ),
    (d = 1 ∨ d = -1) ∧
      ((∀ t : ℝ, rot α t = orthogonalPairedPlaneRotation e e d t) ∨
       (∀ t : ℝ, rot α t = orthogonalPairedPlaneRotation e e d (-t)))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 26000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The orthogonal-product comparison transports each specified spherical
compact type, retaining the full Weyl multiplicity and the operators
of every prescribed compact root rotation.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeDOriginal_compactProduct_sphericalTransport
    [IsKilling ℝ Lie[G]] [ConnectedSpace (Sℝ ⟶ G.X)] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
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
    {n : ℕ} (e₀ : LieAlgebra.Orthogonal.typeD (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let jT : (Sℝ ⟶ T.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
    let K := cartanFixedSubgroup θ
    let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, V) ∞
    let A := subgroupSchemePoints G P Sℝ
    ∀ (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]],
      (homLieDifferential (I := Iₐ T) (J := Iₐ G) jT).toLinearMap.range = a.toSubmodule →
      (∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G])) →
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]),
        (∀ α, IsNormalizedRootHom (IG := Iₐ G) (IC := 𝓘(ℝ, V)) a K.subtype θ hs hi α (φ α)) →
        ∀ (rot : a.root → ℝ → K),
          ∀ (hrot : ∀ α, IsNormalizedRootRotation (IG := Iₐ G) (IK := 𝓘(ℝ, V)) K.subtype (φ α) (rot α)),
          let N := K ⊓ Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))
          let J := Fin (n + 2)
          let Kₘ := (↥(Matrix.specialOrthogonalGroup J ℝ) × ↥(Matrix.specialOrthogonalGroup J ℝ))
          let Vₘ := ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule
          let Iₘ := ModelWithCorners.prod 𝓘(ℝ, Vₘ) 𝓘(ℝ, Vₘ)
          let Nₘ := orthogonalProductSplitNormalizer (Function.Embedding.refl J)
          let Mₘ := (typeD_splitWeylAction (J := J)).ker
          ∃ (C₀ : Type) (hC₀ : Group C₀),
            letI := hC₀
            ∃ (p₀ : C₀ →* K) (c : C₀ →* Kₘ)
            (rotₘ : a.root → ℝ → Kₘ) (hη₀ : ∀ α, rotₘ α 0 = 1)
            (q : (↥N ⧸ A.subgroupOf N) ≃* (↥Nₘ ⧸ Mₘ)),
            Function.Surjective p₀ ∧ Function.Surjective c ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (rotₘ α)) ∧
            IsTypeDPairedRotationFamily rotₘ ∧
            (let Q := IsKilling.rootSystem a
             ∃ (b : Basis J ℝ (Dual ℝ a))
               (hb : Set.range Q.root = Langlands.RootData.rootSetD b) (v : a.root → N),
               (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
               ∀ α, ((q.trans (typeD_splitWeylEquiv (J := J))).trans
                 (evenSignedPermutationWeylEquiv_of_rootSetD Q b hb)) (QuotientGroup.mk (v α)) =
                 RootPairing.weylGroup.ofIdx Q α) ∧
            ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [hX : Module.Finite ℂ X]
              (τ : Representation ℂ Kₘ X)
              (hτ : IsSmoothFiniteRepresentation (I := Iₘ) hX τ),
              let Zₘ := fun α ↦ rootCompactGenerator (I := Iₘ) (rotₘ α) (hη₀ α)
              let Z₀ := fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, V)) (rot α) (hrot α).2.1
              let τₘ := normalizerMultiplicityRepresentation Mₘ (τ.comp Nₘ.subtype)
                (Representation.trivial ℂ ↥Nₘ ℂ)
              IsIrreducible τ → HasRepresentationLevelAtMost hX τ hτ Zₘ 2 →
              Nontrivial (NormalizerMultiplicity Mₘ (τ.comp Nₘ.subtype)
                (Representation.trivial ℂ ↥Nₘ ℂ)) →
              ∃ (σ : Representation ℂ K X)
                (hσ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, V)) hX σ)
                (hσi : IsIrreducible σ),
                HasRepresentationLevelAtMost hX σ hσ Z₀ 2 ∧
                σ.comp p₀ = τ.comp c ∧
                (∀ α t, σ (rot α t) = τ (rotₘ α t)) ∧
                Nonempty (Representation.Equiv
                  (compactMultiplicityRepresentation («μ» := σ) (trivial_comp_cartan_inclusion A K))
                  (τₘ.comp q.toMonoidHom)) ∧
                compactTypeMk (FDRep.of σ) hσ hσi ∈
                  petiteCompactTypes A K Z₀ (Representation.trivial ℂ ↥(A ⊓ K) ℂ) := by
  classical
  intro T _ _ _ jT K _ A a _ _ ht ha φ hφ rot hrot N J Kₘ Vₘ Iₘ Nₘ Mₘ
  let Iₖ := 𝓘(ℝ, V)
  let C := Subgroup.connectedComponentOfOne (Sℝ ⟶ G.X)
  let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
  let emb := Function.Embedding.refl J
  let : IsKilling ℝ (LieAlgebra.Orthogonal.typeD J ℝ) := isKilling_of_equiv e₀.symm
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : Finite ↥(A ⊓ K) := (compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP hT K).1
  obtain ⟨d, d₀, x, u, _, hθd, hCoords, hRoots, S, hp, hps, hpc, hpk, hFc, hForm, hDiff, hExp⟩ :=
    exists_typeDMatrixGraph_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi
      (by omega : 2 ≤ n + 2) e₀ a ha
  let p := S.sourceHom
  let F := S.targetHom
  let graphHom := unitsLieAlgebraEquiv.symm.toLieHom.comp
    ((LieAlgebra.Orthogonal.so' J J ℝ).incl.comp d₀.toLieHom)
  let W := lieSubalgebraModelSubmodule (lieHomomorphismGraph graphHom)
  let Iₑ := 𝓘(ℝ, W)
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : IsTopologicalGroup S.Carrier := topologicalGroup_of_lieGroup Iₑ ∞
  let := hpk
  let pFull := C.subtype.comp p
  let L := K.comap pFull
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
  let Agraph := A.comap pFull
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
        · change (p (lieGroupExp (I := Iₑ) Y)).val = _
          simpa only [one_smul] using (hY 1).1
        · simpa only [one_smul] using (hY 1).2)
  have hCs : Function.Surjective C.subtype := by
    intro z
    refine ⟨⟨z, ?_⟩, rfl⟩
    change z ∈ connectedComponent (1 : Sℝ ⟶ G.X)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  have hpsFull : Function.Surjective pFull := hCs.comp hps
  have hpFullCov : IsCoveringMap pFull := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph
    pFull (hCloc.isLocalHomeomorph.comp hp.isLocalHomeomorph) hpsFull
  have hpcFull : pFull.ker ≤ Subgroup.center S.Carrier := by
    change (C.subtype.comp p).ker ≤ _
    rw [MonoidHom.ker_comp_of_injective p C.subtype Subtype.val_injective]
    exact hpc
  obtain ⟨hCompL, sL, c, hLieL, hpLocal, hcLocal, hcs, hck, hblock⟩ :=
    exists_orthogonalGraphCompactComparison (V := V) (T := J) (J := J)
      pFull hpFullCov hpsFull A K F
      S.contMDiff_targetHom.continuous hkerA hFc hImage
  let := hCompL
  let := sL
  let := hLieL
  let p₀ := pFull.subgroupComap K
  have hp₀s : Function.Surjective p₀ := by
    intro k
    obtain ⟨y, hy⟩ := hpsFull k.val
    exact ⟨⟨y, show pFull y ∈ K from hy.symm ▸ k.property⟩, Subtype.ext hy⟩
  let : Finite ↥(Agraph ⊓ L) := by
    change Finite ↥(A.comap pFull ⊓ K.comap pFull)
    rw [← Subgroup.comap_inf]
    exact finite_comap_of_finite_ker pFull (A ⊓ K)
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
  let rotₘ (α : a.root) := c ∘ liftedRotation α
  have hη₀ (α : a.root) : rotₘ α 0 = 1 := by
    change c (liftedRotation α 0) = 1
    rw [hγ₀, map_one]
  have hηExp (α : a.root) (t : ℝ) : orthogonalProductBlockMatrix (rotₘ α t) =
      NormedSpace.exp (d (t • normalizedRootGenerator (φ α)) : M) := by
    change orthogonalProductBlockMatrix (c (liftedRotation α t)) = _
    rw [← hblock, (hY α t).2, map_smul]
    rfl
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv (0 : J) (1 : J) Fin.zero_ne_one
  obtain ⟨hPaired, _⟩ := typeD_projectedCurves_and_reference_planes (I := Iₐ G) (IK := Iₖ)
    K.subtype a θ hs hi ha φ hφ d hθd x hCoords u hRoots q₀ rotₘ hηExp
  have hηSmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (rotₘ α) := by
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
  let Z (α : a.root) := rootCompactGenerator (I := Iₖ) (liftedRotation α) (hγ₀ α)
  have hprot (α : a.root) (t : ℝ) : p₀ (liftedRotation α t) = rot α t :=
    Subtype.ext (hℓ α t)
  let Z₀ (α : a.root) := rootCompactGenerator (I := Iₖ) (rot α) (hrot α).2.1
  have hDZ₀ : (fun α ↦ homLieDifferential (I := Iₖ) (J := Iₖ) p₀ (Z α)) = Z₀ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom p₀ hpLocal.contMDiff
      (liftedRotation α) (hLiftSmooth α) (hγ₀ α)).symm.trans (by
        simp only [Z₀, rootCompactGenerator_eq_mfderiv]
        rw [show p₀ ∘ liftedRotation α = rot α from funext (hprot α)])
  have hAr : A ≤ pFull.range := MonoidHom.range_eq_top.mpr hpsFull ▸ le_top
  obtain ⟨qₘ, hqₘ, hmat⟩ :=
    exists_typeD_petite_pullback_of_spin_projection (I := Iₖ) (J := J) Agraph L F hmem' hdir' c hcs
      hcLocal.contMDiff hblock liftedRotation hγ₀ hLiftSmooth
  obtain ⟨q₀, hq₀, hdesc⟩ := exists_sphericalCompact_descend_to_central_image (I := Iₖ) (I' := Iₖ)
    pFull A K L hAr hpcFull (Subgroup.map_comap_eq_self_of_surjective hpsFull K) p₀
    (fun _ ↦ rfl) hpLocal Z
  let q := q₀.symm.trans qₘ
  let Q := IsKilling.rootSystem a
  obtain ⟨b, hb, hRootsD⟩ := exists_rootSetD_of_typeD_pairedRootWeights a x u hRoots
  obtain ⟨z, hz, hwz⟩ := exists_typeD_liftedQuarter_reflection_of_exponential (I := Iₐ G) (IK := Iₖ)
    K.subtype a θ hs hi ha φ hφ d x hCoords Agraph L F hmem' hdir' c hblock
    (fun α ↦ liftedRotation α (Real.pi / 2))
    (fun α ↦ by rw [map_smul]; exact (hY α (Real.pi / 2)).2)
    qₘ hqₘ b hb hRootsD
  have hnormal : Subgroup.normalizer (Agraph : Set S.Carrier) =
      (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))).comap pFull :=
    (Subgroup.comap_normalizer_eq_of_le_range hAr).symm
  let v (α : a.root) : N := ⟨(rot α (Real.pi / 2)).val, (rot α (Real.pi / 2)).property, by
    change (rot α (Real.pi / 2)).val ∈ (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X)))
    rw [← hℓ α (Real.pi / 2)]
    change (liftedRotation α (Real.pi / 2)).val ∈
      (Subgroup.normalizer (A : Set (Sℝ ⟶ G.X))).comap pFull
    rw [← hnormal, ← hz α]
    exact (z α).property.2⟩
  have hwv (α : a.root) :
      ((q.trans (typeD_splitWeylEquiv (J := J))).trans
        (evenSignedPermutationWeylEquiv_of_rootSetD Q b hRootsD)) (QuotientGroup.mk (v α)) =
        RootPairing.weylGroup.ofIdx Q α := by
    have hv : pFull (z α).val = (v α).val :=
      (congrArg pFull (hz α)).trans (hℓ α (Real.pi / 2))
    simp only [q, MulEquiv.trans_apply, ← hq₀ (z α) (v α) hv, MulEquiv.symm_apply_apply]
    exact hwz α
  refine ⟨L, inferInstance, p₀, c, rotₘ, hη₀, q, hp₀s, hcs, hηSmooth, hPaired,
    ⟨b, hRootsD, v, fun _ ↦ rfl, hwv⟩, ?_⟩
  intro X _ _ hX τ hτ Zₘ _ τₘ hi hl hnonzero
  let := hnonzero
  obtain ⟨hi', hl', ⟨eMatrix⟩⟩ := hmat hX τ hτ hi hl
  have hnonzero' : Nontrivial (CompactMultiplicity Agraph L
      (Representation.trivial ℂ ↥(Agraph ⊓ L) ℂ) (τ.comp c)) := eMatrix.symm.injective.nontrivial
  obtain ⟨σ, hσ, hσi, hEq, hlσ, ⟨eOriginal⟩⟩ := hdesc hX (τ.comp c)
    (hτ.comp c hcLocal.contMDiff) hi' hl' hnonzero'
  rw [hDZ₀] at hlσ
  have e' : Representation.Equiv
      (compactMultiplicityRepresentation («μ» := σ) (trivial_comp_cartan_inclusion A K))
      (τₘ.comp q.toMonoidHom) :=
    representationEquiv_of_common_quotient q₀ qₘ _ τₘ (eOriginal.symm.trans eMatrix)
  refine ⟨σ, hσ, hσi, hlσ, hEq, fun α t ↦ ?_, ⟨e'⟩, ?_⟩
  · exact (congrArg σ (hprot α t)).symm.trans (DFunLike.congr_fun hEq (liftedRotation α t))
  · exact compactTypeMk_mem_sphericalPetiteCompactTypes_of_multiplicity (I := Iₖ)
      A K Z₀ (FDRep.of σ) hσ hσi hlσ e'.symm.injective.nontrivial

end Langlands.RealCoveringGroups
