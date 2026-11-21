import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalGraphCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAProjectedSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness

/-! # Spherical petite types on the original compact identity component in type A -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule LieGroups Matrix
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor TypeACompactCayley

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

local instance typeASphericalGraphTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeASphericalGraphFiniteDimensional : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))
local instance (priority := 2000) typeASphericalGraphMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The spherical petite classification on the compact identity component
of the original positive-rank split type A group, with the prescribed
Weyl classes for the quarter rotations.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeAOriginalIdentity_sphericalPetite_with_quarter_turns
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
    {n : ℕ} (e₀ : LieAlgebra.SpecialLinear.sl (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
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
  let M := Matrix J J ℝ
  let SL := Matrix.SpecialLinearGroup J ℝ
  let Kₘ := specialLinearOrthogonalSubgroup J
  let Aₘ := specialLinearDiagonalCartan J
  let Iₘ := 𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
  let := typeACompactCayleyChartedSpace (J := J)
  let := typeACompactCayleyLieGroup (J := J)
  let : CompactSpace Kₘ := compactSpace_typeACompactCayley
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
  obtain ⟨d, e, D, _, hθd, hdiag, hD, S, hp, hps, hpc, hpk, _, hFs, hFc, hDiff, hExp⟩ :=
    exists_typeASpecialLinearGraph_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi e₀ a ha hab
  let p := S.sourceHom
  let F := S.targetHom
  let L := K₀.comap p
  let graphHom := (e.trans D.symm).toLieHom
  let W := lieSubalgebraModelSubmodule (lieHomomorphismGraph graphHom)
  let Iₑ := 𝓘(ℝ, W)
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : IsTopologicalGroup S.Carrier := topologicalGroup_of_lieGroup Iₑ ∞
  let := hpk
  have hCartan : (Aₘ).comap F = A.comap (C.subtype.comp p) :=
    typeAOriginalSpecialLinearGraph_comap_cartan G P hP hT n a ht d e D hdiag hD S hDiff
  have hAB : B.comap p = (Aₘ).comap F := hCartan.symm
  have hImageSet : F '' {x | θ (p x).val = (p x).val} = (Kₘ : Set SL) :=
    typeAOriginalSpecialLinearGraph_image_fixed_eq_compact G n θ hs hi d e D hθd hD S hDiff hExp
  have hImage : L.map F = Kₘ := SetLike.coe_injective hImageSet
  obtain ⟨hComp₀, hCompL, c₀, c, F₀, hLie₀, hLie, hF₀, hpLocal, hFLocal⟩ :=
    exists_typeAOriginalCompactComparison_lieStructure G θ A (n + 2) p hp hps F
      S.contMDiff_targetHom.continuous hCartan hImageSet
  let := hComp₀
  let := hCompL
  let := c₀
  let := c
  let := hLie₀
  let := hLie
  let p₀ := p.subgroupComap K₀
  have hBr : B ≤ p.range := MonoidHom.range_eq_top.mpr hps ▸ le_top
  have hAr : Aₘ ≤ F.range := MonoidHom.range_eq_top.mpr hFs ▸ le_top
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
  let η (α : a.root) : ℝ → Kₘ := F₀ ∘ liftedRotation α
  have hη₀ (α : a.root) : η α 0 = 1 := by
    change F₀ (liftedRotation α 0) = 1
    rw [hγ₀, map_one]
  have hηExp (α : a.root) (t : ℝ) : (η α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M)) := by
    change (F₀ (liftedRotation α t)).val.val = _
    rw [hF₀]
    exact (hY α t).2
  obtain ⟨hηSmooth, wₘ, b, y, hy, hwₘ, hClassₘ⟩ :=
    exists_typeA_sphericalPetite_of_matrix_exponential (0 : J) K.subtype d a hdiag θ hs hi
      hθd φ hφ η hη₀ hηExp
  have hLiftSmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ (liftedRotation α) := by
    have hcont : Continuous (liftedRotation α) :=
      (contMDiff_lieGroupExp_smul (I := Iₑ) (Y α)).continuous.subtype_mk _
    intro t
    have hloc := hFLocal (liftedRotation α t)
    exact (hloc.localInverse_contMDiffAt.comp t (hηSmooth α).contMDiffAt).congr_of_eventuallyEq
      (hloc.localInverse_eventuallyEq_left.comp_tendsto (hcont.continuousAt (x := t))).symm
  let Q := IsKilling.rootSystem a
  let β (α : a.root) := p₀ ∘ liftedRotation α
  have hβ₀ (α : a.root) : β α 0 = 1 := by
    change p₀ (liftedRotation α 0) = 1
    rw [hγ₀, map_one]
  let Z (α : a.root) := rootCompactGenerator (I := Iₖ) (liftedRotation α) (hγ₀ α)
  let Z₀ (α : a.root) := rootCompactGenerator (I := Iₖ) (β α) (hβ₀ α)
  let Zₘ (α : a.root) := rootCompactGenerator (I := Iₘ) (η α) (hη₀ α)
  have hDZ₀ : (fun α ↦ homLieDifferential (I := Iₖ) (J := Iₖ) p₀ (Z α)) = Z₀ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom p₀ hpLocal.contMDiff
      (liftedRotation α) (hLiftSmooth α) (hγ₀ α)).symm
  have hDZₘ : (fun α ↦ homLieDifferential (I := Iₖ) (J := Iₘ) F₀ (Z α)) = Zₘ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom F₀ hFLocal.contMDiff
      (liftedRotation α) (hLiftSmooth α) (hγ₀ α)).symm
  obtain ⟨q, hq, hTransfer⟩ := exists_sphericalPetiteClassification_iff_of_common_central_cover
    Q b p F B Aₘ hBr hAr hAB hpc hFc L K₀ Kₘ
    (Subgroup.map_comap_eq_self_of_surjective hps K₀) hImage
    p₀ (fun _ ↦ rfl) hpLocal F₀ hF₀ hFLocal Z
  have hTransfer' := hTransfer wₘ
  change SphericalPetiteClassification Q b B K₀ _ (q.trans wₘ) ↔
    SphericalPetiteClassification Q b Aₘ Kₘ _ wₘ at hTransfer'
  rw [hDZ₀, hDZₘ] at hTransfer'
  let N₀ := K₀ ⊓ Subgroup.normalizer (B : Set C)
  let quarter := Real.pi / 2
  have hy' (α : a.root) : F (liftedRotation α quarter).val = (y α).val :=
    (hF₀ _).symm.trans (hy α).symm
  have hnₘ : Subgroup.normalizer ((Aₘ).comap F : Set S.Carrier) =
      (Subgroup.normalizer (Aₘ : Set SL)).comap F :=
    (Subgroup.comap_normalizer_eq_of_le_range hAr).symm
  have hn₀ : Subgroup.normalizer (B.comap p : Set S.Carrier) =
      (Subgroup.normalizer (B : Set C)).comap p :=
    (Subgroup.comap_normalizer_eq_of_le_range hBr).symm
  have hnorm (α : a.root) : (liftedRotation α quarter).val ∈
      Subgroup.normalizer (B.comap p : Set S.Carrier) := by
    rw [hAB, hnₘ, Subgroup.mem_comap, hy' α]
    exact (y α).property.2
  let z (α : a.root) : ↥(L ⊓ Subgroup.normalizer (B.comap p : Set S.Carrier)) :=
    ⟨(liftedRotation α quarter).val, (liftedRotation α quarter).property, hnorm α⟩
  let v (α : a.root) : N₀ := ⟨(β α quarter).val, (β α quarter).property, by
    change (liftedRotation α quarter).val ∈ (Subgroup.normalizer (B : Set C)).comap p
    rw [← hn₀]
    exact hnorm α⟩
  have hw (α : a.root) : (q.trans wₘ) (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α := by
    rw [MulEquiv.trans_apply, hq (z α) (v α) (y α) rfl (hy' α)]
    exact hwₘ α
  refine ⟨j, ?_⟩
  dsimp only
  rw [hK₀]
  exact ⟨c₀, fun _ ↦ rfl, hLie₀, hComp₀, β, hβ₀, b, q.trans wₘ, hℓ,
    ⟨v, fun α ↦ hℓ α quarter, hw⟩, hTransfer'.mpr hClassₘ⟩

end Langlands.RealCoveringGroups
