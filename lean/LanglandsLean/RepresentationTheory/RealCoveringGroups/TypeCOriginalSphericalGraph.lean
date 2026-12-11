import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalGraphCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalSphericalIdentity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness

/-! # Spherical petite types on the original compact identity component in type C -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule LieGroups Matrix
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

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

local instance typeCSphericalGraphTopologicalGroup : IsTopologicalGroup (Sℝ ⟶ G.X) :=
  topologicalGroup_of_lieGroup (Iₐ G) ∞
local instance typeCSphericalGraphFiniteDimensional : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ (E G))
local instance (priority := 2000) typeCSphericalGraphMatrixTopology
    (J : Type) [Fintype J] : TopologicalSpace (Matrix J J ℝ) :=
  let n : NormedAddCommGroup (Matrix J J ℝ) := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The spherical petite classification on the compact identity component
of the original positive-rank split type C group, with the prescribed
Weyl classes for the quarter rotations.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem exists_typeCOriginalIdentity_sphericalPetite_with_quarter_turns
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
    {n : ℕ} (e₀ : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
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
  let J := Fin (n + 1)
  let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
  let Kₘ := symplecticOrthogonalSubgroup J
  let Aₘ := symplecticDiagonalMatrixSubgroup J
  let : CompleteSpace (E G) := FiniteDimensional.complete ℝ _
  let : LocallyConnectedSpace (Sℝ ⟶ G.X) := ChartedSpace.locallyConnectedSpace (E G) _
  let : Fact (IsOpen (C : Set (Sℝ ⟶ G.X))) := ⟨isOpen_connectedComponent⟩
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hcl : IsClopen (C : Set (Sℝ ⟶ G.X)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let j : K₁ →* C := (K.subtype.comp K₁.subtype).codRestrict C
    (fun k ↦ (hcomponent k.val).mpr k.property)
  let K₀ := j.range
  have hK₀ : K₀ = K.comap C.subtype := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact k.val.property
    · intro hx
      let k : K := ⟨x.val, hx⟩
      exact ⟨⟨k, (hcomponent k).mp x.property⟩, Subtype.ext rfl⟩
  have hCharts := exists_compactLieStructure_comap_subtype_of_clopen (V := V) K C hcl
  rw [← hK₀] at hCharts
  obtain ⟨hComp₀, c₀, hLie₀⟩ := hCharts
  let := hComp₀
  let := c₀
  let := hLie₀
  let : Finite ↥(A ⊓ K) := (compact_inter_original_splitTorus_finite_and_sq_eq_one G P hP hT K).1
  let k₀ (x : ↥(B ⊓ K₀)) : ↥(A ⊓ K) :=
    ⟨x.val.val, x.property.1, show x.val ∈ K.comap C.subtype from hK₀ ▸ x.property.2⟩
  let : Finite ↥(B ⊓ K₀) := Finite.of_injective k₀ (fun x y he ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(A ⊓ K) ↦ z.val) he)))
  obtain ⟨d, e, _, hθd, hdiag, S, hp, hpc, hpk, _, F, hF, hD, hExp⟩ :=
    exists_typeCSymplecticGraph_on_originalIdentityComponent G ϑ hϑ θ hθ hc hs hi
      (Nat.succ_pos n) e₀ a ha hab
  let p := S.sourceHom
  let L := K₀.comap p
  let 𝔰𝔭 := skewAdjointMatricesLieSubalgebra (Matrix.J J ℝ)
  let ϕ := unitsLieAlgebraEquiv.symm.toLieHom.comp (𝔰𝔭.incl.comp e.toLieHom)
  let Iₑ := 𝓘(ℝ, lieSubalgebraModelSubmodule (lieHomomorphismGraph ϕ))
  let : IsTopologicalGroup S.Carrier := topologicalGroup_of_lieGroup Iₑ ∞
  let := hpk
  have hps : Function.Surjective p := S.sourceHom_surjective
  have hBr : B ≤ p.range := MonoidHom.range_eq_top.mpr hps ▸ le_top
  obtain ⟨hFc, hFker⟩ :=
    symplecticMatrixGraph_projection_continuous_and_ker_le_center e S F hF
  obtain ⟨hAB, hAr⟩ := typeCOriginalSymplecticGraph_comap_cartan_and_diagonal_le_range
    G P hP hT (Nat.succ_pos n) θ hs hi a ht d e hdiag hθd S F hF hD hExp
  have hAB' : B.comap p = Aₘ.comap F := hAB.symm
  have hL : (L : Set S.Carrier) = {x | θ (p x).val = (p x).val} := by
    ext x
    change p x ∈ K₀ ↔ θ (p x).val = (p x).val
    rw [hK₀]
    rfl
  have hImage : L.map F = Kₘ := by
    apply SetLike.coe_injective
    change F '' (L : Set S.Carrier) = (Kₘ : Set _)
    rw [hL]
    exact typeCOriginalSymplecticGraph_image_fixed_eq_compact G (Nat.succ_pos n) θ hs hi
      d e hθd S F hF hD hExp
  let p₀ := p.subgroupComap K₀
  let F₀ : L →* Kₘ := (F.comp L.subtype).codRestrict Kₘ
    (fun x ↦ hImage ▸ (show F x.val ∈ L.map F from ⟨x.val, x.property, rfl⟩))
  obtain ⟨m, cₘ, hLieₘ⟩ := exists_symplecticOrthogonalSubgroup_lieStructure (n + 1)
  let Vₘ := Fin m → ℝ
  let Iₘ := 𝓘(ℝ, Vₘ)
  let := cₘ
  let := hLieₘ
  obtain ⟨hCompL, c, hLie, hp₀, hF₀⟩ := exists_compactComparison_lieStructure_of_image_eq
    (V := V) (W := Vₘ) p hp hps F hFc B K₀ Aₘ Kₘ hAB' hImage F₀ (fun _ ↦ rfl)
  let := hCompL
  let := c
  let := hLie
  let : CompactSpace Kₘ := isCompact_iff_compactSpace.mp
    (hImage ▸ (isCompact_iff_compactSpace.mpr hCompL).image hFc)
  let : PathConnectedSpace Kₘ := pathConnectedSpace_symplecticOrthogonalSubgroup
  let : IsTopologicalGroup Kₘ := topologicalGroup_of_lieGroup Iₘ ∞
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
    have he := Set.ext_iff.mp hL (ℓ α t)
    apply he.mpr
    change θ (p (ℓ α t)).val = (p (ℓ α t)).val
    rw [hℓ α t]
    exact (rot α t).property⟩
  have hγ₀ (α : a.root) : liftedRotation α 0 = 1 := Subtype.ext (by
    dsimp [liftedRotation, ℓ]
    rw [zero_smul, lieGroupExp_zero])
  have hγmat (α : a.root) (t : ℝ) : (F₀ (liftedRotation α t)).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M)) := (hY α t).2
  have hγs (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ (liftedRotation α) := by
    have hcont : Continuous (liftedRotation α) :=
      (contMDiff_lieGroupExp_smul (I := Iₑ) (Y α)).continuous.subtype_mk _
    have hmat : ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (F₀ ∘ liftedRotation α) :=
      contMDiff_symplecticCompactMatrixExponential _ _ (hγmat α)
    intro t
    have hloc := hF₀ (liftedRotation α t)
    exact (hloc.localInverse_contMDiffAt.comp t hmat.contMDiffAt).congr_of_eventuallyEq
      (hloc.localInverse_eventuallyEq_left.comp_tendsto (hcont.continuousAt (x := t))).symm
  obtain ⟨w, b, v, hv, hw, hclass⟩ := exists_typeC_sphericalPetite_of_compactComparison
    (fun i j ↦ contMDiff_symplecticOrthogonalSubgroup_entry i j)
    p F B K₀ L hBr hAr hAB' hpc hFker (Subgroup.map_comap_eq_self_of_surjective hps K₀)
    hImage p₀ (fun _ ↦ rfl) hp₀ F₀ (fun _ ↦ rfl) hF₀
    K.subtype d a hdiag θ hs hi ha φ hφ liftedRotation hγ₀ hγs hγmat
  refine ⟨j, c₀, fun _ ↦ rfl, hLie₀, hComp₀, fun α ↦ p₀ ∘ liftedRotation α,
    ?_, b, w, hℓ, ?_, hclass⟩
  · intro α
    change p₀ (liftedRotation α 0) = 1
    rw [hγ₀, map_one]
  · exact ⟨v, fun α ↦ (congrArg Subtype.val (hv α)).trans (hℓ α (Real.pi / 2)), hw⟩

end Langlands.RealCoveringGroups
