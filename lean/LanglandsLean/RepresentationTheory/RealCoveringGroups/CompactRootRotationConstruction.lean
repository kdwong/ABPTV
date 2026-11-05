import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootEndpoint

/-!
# Compact root rotations for given normalized homomorphisms

The home entry is `unitary_shimura.compact_root_rotation_construction` (Theorem II).
The algebraic groups, their real points, subgroups and cocharacters are the original
objects. Subgroup charts are conclusions. The given cocharacter differential, rather
than the existence theorem for normalized homomorphisms, supplies the endpoint identity.
The real-point charts and all tangent identifications are the existing ones.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Opposite Module LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance compactConstructionOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance compactConstructionGrpObj (Y : Grp (Over (Spec R))) : GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance compactConstructionTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance compactConstructionSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance compactConstructionCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance compactConstructionLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance compactConstructionT2 (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] :
    T2Space (S ⟶ Y.X) := realPoints_t2Space Y.X.left
local instance compactConstructionMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance compactConstructionAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
local notation "g" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance compactConstructionFiniteDimensional : FiniteDimensional ℝ g := by
  change FiniteDimensional ℝ (Model G)
  infer_instance

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sign comparison for the original algebraic root, using A1.1.
No algebraic coroot identification is required.

Blueprint: unitary_shimura.compact_root_rotation_construction
-/
theorem algebraic_root_generator_eq_or_eq_neg
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let i : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    ∀ (α : CharacterGroup R T)
      (_hα : α ≠ (0 : T ⟶ 𝔾ₘ R) ∧ ∃ X : g, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left T.X.left P.arrow.hom.hom.left α X)
      (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g),
      φ ≠ 0 → ψ ≠ 0 →
      (∀ v : GroupLieAlgebra (Chart T) (S ⟶ T.X),
        LieAlgebra.ad ℝ g (mfderiv (Chart T) (Chart G) i 1 v) (φ sl2E) =
          mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ)) 1 v • φ sl2E) →
      (∀ v : GroupLieAlgebra (Chart T) (S ⟶ T.X),
        LieAlgebra.ad ℝ g (mfderiv (Chart T) (Chart G) i 1 v) (ψ sl2E) =
          mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ)) 1 v • ψ sl2E) →
      (∀ X, φ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (φ X)) →
      (∀ X, ψ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (ψ X)) →
      normalizedRootGenerator (L := g) ψ = normalizedRootGenerator (L := g) φ ∨
        normalizedRootGenerator (L := g) ψ = -normalizedRootGenerator (L := g) φ := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (P : Grp (Over (Spec R))).X.left :=
    isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over (Spec R))).X.hom := hT.smooth
  dsimp only
  intro α hα φ ψ hφ hψ heφ heψ hτφ hτψ
  obtain ⟨n, c, hLie, hj, _, _, e, eA, dθ, _, heA, hdθ, _, _, hrad, ha,
      hCartan, hsplit, hbij, _, _⟩ :=
    exists_splitCartan_lie_comparison (W := Model G) G P hP hT ϑ hϑ θ hθ B hA hc
  let := c
  let := hLie
  let := hrad
  let a := (LieGroups.homLieHom (borelThetaIntersection θ B).subtype hj).range
  let := hCartan
  let := hsplit
  let d : a → ℝ := fun h ↦
    mvfderiv (Chart (P : Grp (Over (Spec R))))
      (fun t ↦ (characterRealUnit α t : ℝ)) 1 (eA.symm h)
  have hd := hbij.mapsTo hα
  let β : a.root := ⟨⟨d, hd.2⟩, by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.1⟩⟩
  let jT : (S ⟶ (P : Grp (Over (Spec R))).X) →* (S ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (op S)).hom
  have he (f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g)
      (hf : ∀ v : GroupLieAlgebra (Chart (P : Grp (Over (Spec R))))
          (S ⟶ (P : Grp (Over (Spec R))).X),
        LieAlgebra.ad ℝ g (mfderiv (Chart (P : Grp (Over (Spec R)))) (Chart G)
          jT 1 v) (f sl2E) =
        mvfderiv (Chart (P : Grp (Over (Spec R))))
          (fun t ↦ (characterRealUnit α t : ℝ)) 1 v • f sl2E) :
      f sl2E ∈ weightSpace g (β.1 : a → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅(h : g), f sl2E⁆ = d h • f sl2E
    have hv := hf (eA.symm h)
    rw [← heA, eA.apply_symm_apply] at hv
    exact hv
  exact ambient_cartan_root_generator_eq_or_eq_neg a dθ ha β φ ψ hφ hψ
    (he φ heφ) (he ψ heψ) (fun X ↦ (hτφ X).trans (hdθ _).symm)
    (fun X ↦ (hτψ X).trans (hdθ _).symm)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Theorem II: compact subgroup structures, the unique compact rotation, its
ambient exponential, its prescribed coroot endpoint, and the simultaneous sign alternatives.
The normalized homomorphisms and their differential identities are the given hypotheses.

Blueprint: unitary_shimura.compact_root_rotation_construction
-/
theorem compact_root_rotation_construction
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    {V W : Type*} [Group V] [TopologicalSpace V] [T2Space V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W V] [LieGroup 𝓘(ℝ, W) ∞ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) V)
    (hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, W)) C)
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    let T := (P : Grp (Over (Spec R)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T.X.hom := hT.smooth
    let i : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    ∀ (α : CharacterGroup R T) (f : CocharacterGroup R T)
      (_hα : α ≠ (0 : T ⟶ 𝔾ₘ R) ∧ ∃ X : g, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left T.X.left P.arrow.hom.hom.left α X)
      (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g) (hφ : φ ≠ 0)
      (hd : @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G)
        (cocharacterRealMap (f ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ)) (φ sl2H))
      (heφ : ∀ v : GroupLieAlgebra (Chart T) (S ⟶ T.X),
        LieAlgebra.ad ℝ g (mfderiv (Chart T) (Chart G) i 1 v) (φ sl2E) =
          mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ)) 1 v • φ sl2E)
      (hτφ : ∀ X, φ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (φ X))
      (Φ : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
      (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ Φ)
      (hdΦ : ∀ X, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) Φ 1 X = φ (sl2TangentLieEquiv X))
      (F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* V)
      (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ F)
      (hFproj : C.proj.comp F = Φ.comp sl2DoubleCover.proj),
    let K := cartanFixedSubgroup θ
    let Kt := C.preimage K
    CompactSpace K ∧ CompactSpace Kt ∧
    ∃ (n : ℕ) (c : ChartedSpace (Fin n → ℝ) K) (d : ChartedSpace (Fin n → ℝ) Kt),
      let := c
      let := d
      let I := 𝓘(ℝ, Fin n → ℝ)
      ∃ (hK : LieGroup I ∞ K) (hKt : LieGroup I ∞ Kt),
        let := hK
        let := hKt
        (IsEmbedding (K.subtype : K → (S ⟶ G.X)) ∧
          ContMDiff I (Chart G) ∞ K.subtype ∧
          ∀ x : K, Function.Injective (mfderiv I (Chart G) K.subtype x)) ∧
        (IsEmbedding (Kt.subtype : Kt → V) ∧ ContMDiff I 𝓘(ℝ, W) ∞ Kt.subtype ∧
          ∀ x : Kt, Function.Injective (mfderiv I 𝓘(ℝ, W) Kt.subtype x)) ∧
        IsLieGroupDoubleCover (IE := I) (IG := I) (preimageCover C K) ∧
        IsLocalDiffeomorph I I ∞ (fun x : Kt ↦ C.proj.subgroupComap K x) ∧
        normalizedRootGenerator (L := g) φ ∈
          LinearMap.range (mfderiv I (Chart G) K.subtype 1).toLinearMap ∧
        ∃ c₀ : ℝ → Kt,
          IsNormalizedRootRotation (IG := Chart G) (IK := I) (C.proj.comp Kt.subtype) φ c₀ ∧
          (∀ δ, IsNormalizedRootRotation (IG := Chart G) (IK := I)
            (C.proj.comp Kt.subtype) φ δ → δ = c₀) ∧
          ∃ Z : GroupLieAlgebra 𝓘(ℝ, W) V,
            @Eq (Model G) (mfderiv 𝓘(ℝ, W) (Chart G) C.proj 1 Z)
              (normalizedRootGenerator (L := g) φ) ∧
            (∀ Y, @Eq (Model G) (mfderiv 𝓘(ℝ, W) (Chart G) C.proj 1 Y)
              (normalizedRootGenerator (L := g) φ) → Y = Z) ∧
            Z ∈ LinearMap.range (mfderiv I 𝓘(ℝ, W) Kt.subtype 1).toLinearMap ∧
            (∀ t, (c₀ t : V) = lieGroupExp (I := 𝓘(ℝ, W)) (t • Z)) ∧
            (∀ t, (c₀ t : V) = F (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)) ∧
            (∀ t, C.proj (c₀ t : V) = Φ (sl2Rotation t)) ∧
            (c₀ Real.pi : V) ∈ C.preimage (compactCartanIntersection θ B) ∧
            C.proj (c₀ Real.pi : V) = Φ (-1) ∧
            Φ (-1) = cocharacterRealMap (f ≫ P.arrow) (-1) ∧
            ∀ (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g), ψ ≠ 0 →
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G)
                (cocharacterRealMap (f ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ)) (ψ sl2H) →
              (∀ v : GroupLieAlgebra (Chart T) (S ⟶ T.X),
                LieAlgebra.ad ℝ g (mfderiv (Chart T) (Chart G) i 1 v) (ψ sl2E) =
                  mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ)) 1 v • ψ sl2E) →
              (∀ X, ψ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (ψ X)) →
              (∃! δ, IsNormalizedRootRotation (IG := Chart G) (IK := I)
                (C.proj.comp Kt.subtype) ψ δ) ∧
              ∀ δ, IsNormalizedRootRotation (IG := Chart G) (IK := I)
                (C.proj.comp Kt.subtype) ψ δ →
                ((normalizedRootGenerator (L := g) ψ = normalizedRootGenerator (L := g) φ ∧
                    δ = c₀) ∨
                  (normalizedRootGenerator (L := g) ψ = -normalizedRootGenerator (L := g) φ ∧
                    δ = fun t ↦ c₀ (-t))) ∧
                (δ Real.pi = c₀ Real.pi ∨ δ Real.pi = (c₀ Real.pi)⁻¹) := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (P : Grp (Over (Spec R))).X.left :=
    isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over (Spec R))).X.hom := hT.smooth
  dsimp only
  intro α f hα φ hφ hd heφ hτφ Φ hΦ hdΦ F hF hFproj
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : IsTopologicalGroup V := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : T2Space (points ℝ G.X.left ℝ) := realPoints_t2Space G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : ϑ.hom.hom.left.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (ϑ.hom.hom.left.asOver (Spec R)) :=
    inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap ϑ.hom.hom.left from funext hθ]
    exact continuous_realPointsMap _
  have hinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (S ⟶ G.X) → (S ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm))]
    exact hs
  obtain ⟨hKc, hKtc, n, c, d, hK, hKt, hinc, htinc, hcov, hloc⟩ :=
    cartanFixedSubgroups_lieStructure G C hC ϑ hϑ θ hθ hc
  let := c
  let := d
  let := hK
  let := hKt
  let K := cartanFixedSubgroup θ
  let Kt := C.preimage K
  let I := 𝓘(ℝ, Fin n → ℝ)
  let j := C.proj.comp Kt.subtype
  have hj : ContMDiff I (Chart G) ∞ j := hC.2.comp htinc.2.1
  let : Finite j.ker := preimage_proj_comp_ker_finite C K
  have hfix (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g)
      (hτ : ∀ X, ψ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (ψ X)) :
      normalizedRootGenerator (L := g) ψ ∈
        (fixedLieSubalgebra (mulAutDifferential θ hs hsi)).toSubmodule := by
    apply (mem_fixedLieSubalgebra _ _).mpr
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator,
      mulAutDifferential_apply] using
      (hτ sl2CompactGenerator).symm
  have hrange := range_mfderiv_preimage_cartanFixedSubgroup
    (IG := Chart G) (IK := I) θ C hs hsi hC.1 hj
  have hex (ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g)
      (hτ : ∀ X, ψ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (ψ X)) :
      ∃! c₀, IsNormalizedRootRotation (IG := Chart G) (IK := I) j ψ c₀ := by
    apply exists_unique_normalizedRootRotation_of_mem_range j hj ψ
    rw [hrange]
    exact hfix ψ hτ
  obtain ⟨c₀, hc₀, huniq⟩ := hex φ hτφ
  let X := rootCompactGenerator (I := I) c₀ hc₀.2.1
  let Z : GroupLieAlgebra 𝓘(ℝ, W) V := mfderiv I 𝓘(ℝ, W) Kt.subtype 1 X
  have hZ : @Eq (Model G) (mfderiv 𝓘(ℝ, W) (Chart G) C.proj 1 Z)
              (normalizedRootGenerator (L := g) φ) := by
    have hchain := mfderiv_comp (I := I) (I' := 𝓘(ℝ, W)) (I'' := Chart G)
      (1 : Kt) (hC.2.mdifferentiableAt (by simp)) (htinc.2.1.mdifferentiableAt (by simp))
    have h := congrArg (fun A ↦ A X) hchain
    exact h.symm.trans (hc₀.mfderiv_rootCompactGenerator hj)
  refine ⟨hKc, hKtc, n, c, d, hK, hKt, hinc, htinc, hcov, hloc, ?_,
    c₀, hc₀, huniq, Z, hZ, ?_, ⟨X, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [range_mfderiv_cartanFixedSubgroup θ hs hsi hinc.2.1]
    exact hfix φ hτφ
  · intro Y hY
    let : Finite C.proj.ker := proj_ker_finite C
    exact injective_mfderiv_of_finite_ker C.proj hC.2 (hY.trans hZ.symm)
  · intro t
    rw [oneParameter_eq_lieGroupExp hc₀.1 hc₀.2.1 hc₀.2.2.1 t]
    exact (lieGroupExp_naturality Kt.subtype htinc.2.1 (t • X)).trans
      (congrArg (lieGroupExp (I := 𝓘(ℝ, W)))
        ((mfderiv I 𝓘(ℝ, W) Kt.subtype 1).map_smul t X))
  · exact congrFun (rootRotation_eq_sl2RotationLift_of_differential
      sl2DoubleCover sl2DoubleCover_isCoveringMap C hC.1 K φ c₀ hc₀ hj
      F hF.continuous Φ hΦ hFproj hdΦ)
  · exact congrFun (hc₀.project_eq_map_sl2Rotation hj Φ hΦ hdΦ)
  · exact IsNormalizedRootRotation.pi_mem_preimage_compactCartanIntersection
      G.X.left P f θ B hA.symm hs hsi φ hτφ Φ hΦ hdΦ hd C c₀ hc₀ hj
  · exact hc₀.project_pi_eq_map_neg_one hj Φ hΦ hdΦ
  · exact map_neg_one_eq_cocharacter_of_differential G.X.left (f ≫ P.arrow) φ Φ hΦ hdΦ hd
  · intro ψ hψ _ heψ hτψ
    refine ⟨hex ψ hτψ, ?_⟩
    intro δ hδ
    have hsign := algebraic_root_generator_eq_or_eq_neg G P hP hT ϑ hϑ θ hθ B hA hc
      α hα φ ψ hφ hψ heφ heψ hτφ hτψ
    rcases hsign with heq | hneg
    · have heq' := hc₀.eq_of_generator_eq hδ hj heq
      exact ⟨Or.inl ⟨heq, heq'⟩, Or.inl (congrFun heq' Real.pi)⟩
    · have hrev := (hc₀.reverse_of_generator_eq_neg hj hneg).eq_of_generator_eq hδ hj rfl
      exact ⟨Or.inr ⟨hneg, hrev⟩,
        Or.inr ((congrFun hrev Real.pi).trans (hc₀.map_neg Real.pi))⟩

end Langlands.RealCoveringGroups
