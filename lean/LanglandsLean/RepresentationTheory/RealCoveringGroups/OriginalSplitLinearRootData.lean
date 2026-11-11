import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence

/-!
# Construction of the original split-linear root data

The original algebraic torus and Cartan involution supply the Cartan,
algebraic root characters and coroots, normalized rank-one homomorphisms,
smooth integrations, and compact subgroup-valued rotations. The compact
chart is constructed once, independently of the existence of any root.
The full reductive Lie algebra and its central directions are retained.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator LieGroup

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "Model" X:arg => (Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Chart" X:arg => 𝓘(ℝ, Model X)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)

private theorem lie_eq_zero_of_negated_cartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ x : a, θ (x : L) = -(x : L)) (x y : a) :
    ⁅(x : L), (y : L)⁆ = 0 := by
  have hfix : θ ⁅(x : L), (y : L)⁆ = ⁅(x : L), (y : L)⁆ := by
    rw [θ.map_lie, ha, ha, lie_neg, neg_lie, neg_neg]
  have hneg := ha ⟨⁅(x : L), (y : L)⁆, a.lie_mem x.property y.property⟩
  have heq : ⁅(x : L), (y : L)⁆ = -⁅(x : L), (y : L)⁆ := hfix.symm.trans hneg
  have hadd : ⁅(x : L), (y : L)⁆ + ⁅(x : L), (y : L)⁆ = 0 := by
    simpa only [neg_add_cancel] using congrArg (fun z ↦ z + ⁅(x : L), (y : L)⁆) heq
  have htwo : (2 : ℝ) • ⁅(x : L), (y : L)⁆ = 0 := by rwa [two_smul]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  (θ : MulAut (SR ⟶ G.X))

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "KC" => cartanFixedSubgroup θ

set_option backward.isDefEq.respectTransparency false in
omit [GeometricallyConnected G.X.hom] in
private theorem exists_original_rankOneHom
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G) :
    ∃ f : RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X),
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f ∧
      ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ (sl2TangentLieEquiv v) := by
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : IsAlgebraicGroup G.X.left (Spec RR) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  obtain ⟨f, hf, _⟩ := existsUnique_rankOneHom_of_algebraicGroup G.X.left (I := Chart G) φ
  exact ⟨f, hf⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original split torus and algebraic Cartan involution construct all
original normalized root, coroot, integration and compact-rotation data.
The compact subgroup chart is constructed on the original fixed subgroup,
including when the root system is empty.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitLinear_root_data
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B : Subgroup (SR ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P SR) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T).X.hom := hT.smooth
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) KC),
      let := cK
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ hLK : LieGroup IK ∞ KC,
        let := hLK
        ∃ hcomp : CompactSpace KC,
          let := hcomp
          ∃ (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
            (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
            (hK : ContMDiff IK (Chart G) ∞ (KC).subtype)
            (a : LieSubalgebra ℝ (Tangent G)) (hCartan : a.IsCartanSubalgebra),
            let := hCartan
            ∃ htri : IsTriangularizable ℝ a (Tangent G),
              let := htri
              ∃ eA : Tangent T ≃ₗ[ℝ] a,
                (let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) :=
                  ((yonedaGrp.map P.arrow).app (op SR)).hom
                  ∀ v, (eA v : Tangent G) =
                    LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v) ∧
                (∀ x : a, mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G)) ∧
                (∀ x y : a, ⁅(x : Tangent G), (y : Tangent G)⁆ = 0) ∧
                ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
                  (rot : a.root → ℝ → KC)
                  (f : a.root → RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X))
                  (χ : a.root → CharacterGroup RR T) (c : a.root → CocharacterGroup RR T),
                  (∀ i, IsNormalizedRootHom (IG := Chart G) (IC := IK)
                    a (KC).subtype θ hs hi i (φ i)) ∧
                  (∀ i, IsNormalizedRootRotation (IG := Chart G) (IK := IK)
                    (KC).subtype (φ i) (rot i)) ∧
                  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i)) ∧
                  (∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
                    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f i) 1 v =
                      φ i (sl2TangentLieEquiv v)) ∧
                  (let : P.arrow.hom.hom.left.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
                    ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
                      (T).X.left P.arrow.hom.hom.left (χ i) (φ i sl2E)) ∧
                  (let : P.arrow.hom.hom.left.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
                    ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
                      (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left
                        (T).X.left P.arrow.hom.hom.left ξ X) → ∃ i, χ i = ξ) ∧
                  (∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v)) ∧
                  (∀ i, IsAlgebraicCoroot P.arrow (χ i) (c i)) ∧
                  ∀ i, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c i ≫ P.arrow))
                    (1 : ℝˣ) (1 : ℝ) = φ i sl2H := by
  classical
  let smoothG : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let affineT : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T).X.hom := hT.smooth
  let smoothT : Smooth ((T).X.left ↘ Spec RR) := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
  let algebraicG : IsAlgebraicGroup G.X.left (Spec RR) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  dsimp only
  let hcomp : CompactSpace KC :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  obtain ⟨nK, cK, hLK, hK, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hreal
  let := cK
  let := hLK
  let := hcomp
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let : ϑ.hom.hom.left.IsOver (Spec RR) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (ϑ.hom.hom.left.asOver (Spec RR)) :=
    inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (SR ⟶ G.X) → (SR ⟶ G.X)) = realPointsMap ϑ.hom.hom.left
      from funext hreal]
    exact contMDiff_realPointsMap G.X.left ϑ.hom.hom.left
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (SR ⟶ G.X) → (SR ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hθinv x).symm))]
    exact hs
  let A := borelThetaIntersection θ B
  obtain ⟨nA, cA, hLA, hj, _, _, eG, eA, dθ, heG, heA, hdθ,
      hinv, hpos, hrad, hneg, hCartan, htri, hroots, hweight, _⟩ :=
    exists_splitCartan_lie_comparison (W := Model G) G P hP hT ϑ hϑ θ hreal B hA hc
  let := cA
  let := hLA
  let a := (LieGroups.homLieHom A.subtype hj).range
  let := hCartan
  let := htri
  let := hrad
  let : FiniteDimensional ℝ (Tangent G) := by
    change FiniteDimensional ℝ (Model G)
    infer_instance
  let : FiniteDimensional ℝ (derivedSeries ℝ (Tangent G) 1) := inferInstance
  let : (a.comap (derivedSeries ℝ (Tangent G) 1).incl).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ (a.comap (derivedSeries ℝ (Tangent G) 1).incl)
      (derivedSeries ℝ (Tangent G) 1) :=
    Langlands.RootData.isTriangularizable_comap_ideal a _
  have hθder : mulAutDifferential θ hs hi = dθ := LieEquiv.ext fun X ↦ (hdθ X).symm
  have ha (x : a) : mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G) := by
    rw [hθder]
    exact hneg x
  let : IsKilling ℝ (derivedSeries ℝ (Tangent G) 1) := isKilling_derivedSeries
  have hcart : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)) := by
    rw [hθder]
    exact ⟨hinv, hpos⟩
  have hab (x y : a) : ⁅(x : Tangent G), (y : Tangent G)⁆ = 0 :=
    lie_eq_zero_of_negated_cartan a (mulAutDifferential θ hs hi) ha x y
  have hχ_exists (i : a.root) :
      ∃ ξ : CharacterGroup RR T,
        (ξ ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ ∃ X : Tangent G, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left ξ X) ∧
        (fun x : a ↦ mvfderiv (Chart T) (fun t ↦ (characterRealUnit ξ t : ℝ))
          1 (eA.symm x)) = (i.1 : a → ℝ) := by
    obtain ⟨ξ, hξ, hdξ⟩ := hroots.surjOn
      ⟨show (i.1 : a → ℝ) ≠ 0 from a.isNonZero_coe_root i, i.1.genWeightSpace_ne_bot⟩
    exact ⟨ξ, hξ, hdξ⟩
  choose χ hχmem hχd using hχ_exists
  have hdχ (i : a.root) (v : Tangent T) :
      characterTangentFunctional T (χ i) v = i.1 (eA v) := by
    change @Eq ℝ (mvfderiv (Chart T)
      (fun t : SR ⟶ (T).X ↦ (characterRealUnit (χ i) t : ℝ)) 1 v) (i.1 (eA v))
    simpa only [eA.symm_apply_apply] using congrFun (hχd i) (eA v)
  have hα (i : a.root) (v : Tangent T) :
      @Eq ℝ (i.1 (eA v)) (mfderiv (Chart T) 𝓘(ℝ, ℝ) (characterRealUnit (χ i)) 1 v) :=
    (hdχ i v).symm.trans (characterRealValue_mvfderiv_eq_mfderiv T (χ i) v)
  let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
  let corootScheme := @existsUnique_algebraicCoroot_and_mfderiv_eq_with_nonzero_weight
    (T).X.left G.X.left (originalCompactComponentsOver T) (originalCompactComponentsOver G)
    (originalCompactComponentsGrpObj T) algebraicG affineT smoothT smoothG
  let corootReductive := @corootScheme hrad
  let coroot := @corootReductive a hCartan htri
  have hc_exists (i : a.root) :
      ∃ c : CocharacterGroup RR T, IsAlgebraicCoroot P.arrow (χ i) c ∧
        mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ P.arrow))
          (1 : ℝˣ) (1 : ℝ) ∈ a := by
    obtain ⟨β, _, _, _, ⟨c, hc, _⟩, hd⟩ :=
      coroot hT P.arrow eA.toLinearEquiv heA θ hs hi hcart ha (χ i) i (hα i)
    exact ⟨c, hc, (hd c hc).symm ▸ (IsKilling.coroot β).property⟩
  choose c hcRoot hcmem using hc_exists
  have hφ_exists (i : a.root) :
      ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G,
        φ ≠ 0 ∧
        φ sl2H = mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c i ≫ P.arrow))
          (1 : ℝˣ) (1 : ℝ) ∧
        (∀ v : Tangent T,
          LieAlgebra.ad ℝ (Tangent G)
            (mfderiv (Chart T) (Chart G) J 1 v) (φ sl2E) =
            mvfderiv (Chart T) (fun t ↦ (characterRealUnit (χ i) t : ℝ)) 1 v • φ sl2E) ∧
        ∀ X, φ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (φ X) := by
    exact exists_normalized_algebraicRootHom G P hP hT ϑ hϑ θ hreal B hA hc
      (χ i) (hχmem i) (c i) (hcRoot i)
  choose φ hφ hH hE hτ using hφ_exists
  have hEig (i : a.root) : φ i sl2E ∈ weightSpace (Tangent G) (i.1 : a → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro x
    have hx := hE i (eA.symm x)
    rw [← heA, eA.apply_symm_apply] at hx
    have hd := congrFun (hχd i) x
    change LieAlgebra.ad ℝ (Tangent G) (x : Tangent G) (φ i sl2E) = _ at hx
    rw [hd] at hx
    exact hx
  have hNorm (i : a.root) : IsNormalizedRootHom (IG := Chart G) (IC := IK)
      a (KC).subtype θ hs hi i (φ i) := by
    refine ⟨hK, hφ i, ?_, hEig i, ?_, hτ i⟩
    · rw [hH i]
      exact hcmem i
    · rw [range_mfderiv_cartanFixedSubgroup (IK := IK) θ hs hi hK]
      apply (mem_fixedLieSubalgebra (L := Tangent G) _ _).mpr
      change mfderiv (Chart G) (Chart G) θ 1 (φ i sl2CompactGenerator) =
        φ i sl2CompactGenerator
      simpa only [normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
        (hτ i sl2CompactGenerator).symm
  let : Finite (KC).subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  have hrot_exists (i : a.root) :
      ∃ rot : ℝ → KC, IsNormalizedRootRotation (IG := Chart G) (IK := IK)
        (KC).subtype (φ i) rot :=
    (exists_unique_normalizedRootRotation (IG := Chart G) (IC := IK)
      a (KC).subtype θ hs hi i (φ i) (hNorm i)).exists
  choose rot hrot using hrot_exists
  have hf_exists (i : a.root) :
      ∃ f : RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X),
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f ∧
        ∀ v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 v = φ i (sl2TangentLieEquiv v) := by
    exact exists_original_rankOneHom G (φ i)
  choose f hf hdf using hf_exists
  have hG_id (X : Tangent G) : eG X = X := by rw [heG, mfderiv_id]; rfl
  have hG_symm (X : Tangent G) : eG.symm X = X :=
    (hG_id (eG.symm X)).symm.trans (eG.apply_symm_apply X)
  have hχ (i : a.root) : χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧
      IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left (χ i) (φ i sl2E) := by
    refine ⟨(hχmem i).1, ?_⟩
    have hw : φ i sl2E ∈ rootSpace a (i.1 : a → ℝ) :=
      weightSpace_le_genWeightSpace (Tangent G) _ (hEig i)
    have h := (hweight (χ i) (φ i sl2E)).mp (by
      change φ i sl2E ∈ rootSpace a (fun x : a ↦ mvfderiv (Chart T)
        (fun t ↦ (characterRealUnit (χ i) t : ℝ)) 1 (eA.symm x))
      rw [hχd i]
      exact hw)
    exact (hG_symm (φ i sl2E)) ▸ h
  have hχall (ξ : CharacterGroup RR T) (hξ : ξ ≠ (0 : T ⟶ 𝔾ₘ RR))
      (hw : ∃ X : Tangent G, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left ξ X) :
      ∃ i, χ i = ξ := by
    let ψ (x : a) : ℝ := mvfderiv (Chart T) (fun t ↦ (characterRealUnit ξ t : ℝ))
      1 (eA.symm x)
    have hψ : ψ ≠ 0 ∧ rootSpace a ψ ≠ ⊥ := hroots.mapsTo ⟨hξ, hw⟩
    let wt : Weight ℝ a (Tangent G) := ⟨ψ, hψ.2⟩
    let i : a.root := ⟨wt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ.1⟩⟩
    refine ⟨i, hroots.injOn (hχmem i) ⟨hξ, hw⟩ ?_⟩
    exact hχd i
  exact ⟨nK, cK, hLK, hcomp, hs, hi, hK, a, hCartan, htri, eA.toLinearEquiv,
    heA, ha, hab, φ, rot, f, χ, c, hNorm, hrot, hf, hdf, hχ, hχall, hdχ, hcRoot,
    fun i ↦ (hH i).symm⟩

end Langlands.RealCoveringGroups
