import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRootIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedRankOneCoverLift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanLieComparison

/-!
# Root homomorphisms for the original algebraic root

The home entry is `unitary_shimura.algebraic_root_homomorphisms` (Theorem I).
The algebraic group, torus, root, and coroot are the original objects. The
canonical real-point atlases and the usual tangent identification for SL2
are retained. The algebraic root and coroot predicates express the original
adjoint weight and algebraic root reflection, respectively.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Topology Opposite Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori LieAlgebra
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory

namespace Langlands.RealCoveringGroups

section LieRootComparison

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℝ a L]

local instance : IsKilling ℝ (derivedSeries ℝ L 1) := isKilling_derivedSeries
local instance : (a.comap (derivedSeries ℝ L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

private theorem exists_normalizedRootHom_with_coroot
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (ha : ∀ x : a, θ (x : L) = -(x : L)) (α : a.root)
    (β : LieModule.Weight ℝ (a.comap (derivedSeries ℝ L 1).incl) (derivedSeries ℝ L 1))
    (hβ : ∀ x : a.comap (derivedSeries ℝ L 1).incl, β x = α.1 ⟨x.1.1, x.2⟩) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L,
      φ ≠ 0 ∧ φ sl2H = ((IsKilling.coroot β : derivedSeries ℝ L 1) : L) ∧
      φ sl2E ∈ LieModule.weightSpace L (α.1 : a → ℝ) ∧
      ∀ X, φ (sl2NegativeTranspose X) = θ (φ X) := by
  obtain ⟨β', hβ', φ, hφ, hH, hE, hτ⟩ :=
    exists_ambient_cartan_root_sl2Hom a θ hθ ha α
  have heq : β'.1 = β := LieModule.Weight.ext fun x ↦ (hβ' x).trans (hβ x).symm
  refine ⟨φ, hφ, ?_, hE, hτ⟩
  exact hH.trans (congrArg
    (fun w : LieModule.Weight ℝ (a.comap (derivedSeries ℝ L 1).incl)
      (derivedSeries ℝ L 1) ↦ ((IsKilling.coroot w : derivedSeries ℝ L 1) : L)) heq)

end LieRootComparison

section OriginalSchemeNormalization
local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension Q) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
variable {A G : Scheme} [A.Over (Spec R)] [G.Over (Spec R)]
  [GrpObj (A.asOver (Spec R))] [IsAlgebraicGroup G (Spec R)]
  [IsAffine A] [Smooth (A ↘ Spec R)] [Smooth (G ↘ Spec R)]
local notation "T" => Grp.mk (A.asOver (Spec R))
local notation "B" => Grp.mk (G.asOver (Spec R))
attribute [local instance] originalCorootAmbientAffine originalCorootPointTopology
  originalCorootPointCharts originalCorootPointLieGroup originalCorootPointMinSmoothness
local notation "𝔞₀" => GroupLieAlgebra (Chart A) (points ℝ A ℝ)
local notation "𝔤" => GroupLieAlgebra (Chart G) (points ℝ G ℝ)
local notation "D" => derivedSeries ℝ 𝔤 1
variable [HasCentralRadical ℝ (GroupLieAlgebra (Chart G) (points ℝ G ℝ))]
attribute [local instance] originalCorootAmbientFiniteDimensional originalCorootDerivedKilling
variable (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart G) (points ℝ G ℝ))) [a.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℝ a (GroupLieAlgebra (Chart G) (points ℝ G ℝ))]
attribute [local instance] originalCorootDerivedCartan originalCorootDerivedTriangularizable
  originalCorootTorusFiniteType originalCorootTorusAffine originalCorootTorusSmooth
  originalCorootTorusStructureSmooth originalCorootAmbientStructureSmooth originalCorootAmbientSmooth
set_option maxHeartbeats 800000 in
private theorem normalizedRootHom_of_comparison
    (hA : IsSplitTorus ℝ T) (i : T ⟶ B) [IsClosedImmersion i.hom.hom.left]
    (e : 𝔞₀ ≃ₗ[ℝ] a)
    (he : let j : points ℝ A ℝ →* points ℝ G ℝ := ((yonedaGrp.map i).app (op S)).hom
          ∀ v : 𝔞₀, (e v : 𝔤) = LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j v)
    (θ : MulAut (points ℝ G ℝ))
    (hθ : ContMDiff (Chart G) (Chart G) ∞ θ) (hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθ hθi)))
    (ha : ∀ x : a, mulAutDifferential θ hθ hθi (x : 𝔤) = -(x : 𝔤))
    (α : CharacterGroup R T) (αLie : a.root)
    (hα : ∀ v : 𝔞₀, @Eq ℝ (αLie.1 (e v))
      (mfderiv (Chart A) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : points ℝ A ℝ) v))
    (c : CocharacterGroup R T) (hc : IsAlgebraicCoroot i α c) :
    ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤,
      φ ≠ 0 ∧
      @Eq (Model G) (φ sl2H)
        (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ i)) (1 : ℝˣ) (1 : ℝ)) ∧
      φ sl2E ∈ LieModule.weightSpace 𝔤 (αLie.1 : a → ℝ) ∧
      ∀ X, φ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (φ X) := by
  obtain ⟨β, _, hβ, _, _, hd⟩ :=
    existsUnique_algebraicCoroot_and_mfderiv_eq_with_nonzero_weight a hA i e he θ hθ hθi hCartan ha α αLie hα
  obtain ⟨φ, hφ, hH, hE, hτ⟩ :=
    exists_normalizedRootHom_with_coroot a (mulAutDifferential θ hθ hθi) hCartan ha αLie β hβ
  exact ⟨φ, hφ, hH.trans (hd c hc).symm, hE, hτ⟩
end OriginalSchemeNormalization

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "E" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, E Y)

local instance rootHomOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance rootHomGroup (Y : Grp (Over (Spec R))) : GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance rootHomTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance rootHomStructureSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance rootHomCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (E Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance rootHomLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance rootHomT2Space (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] :
    T2Space (S ⟶ Y.X) := realPoints_t2Space Y.X.left
local instance rootHomMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance rootHomComplexClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

section OriginalRoot

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)

local notation "T" => Subobject.underlying.obj P
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)
local notation "𝔞₀" => GroupLieAlgebra (Chart T) (S ⟶ Grp.X T)
local notation "D" => derivedSeries ℝ 𝔤 1

local instance rootHomFiniteDimensional : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ (E G)
  infer_instance

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency true in
/-- A normalized nonzero Lie homomorphism for the original algebraic root,
with the differential of its original algebraic coroot as diagonal value.

Blueprint: unitary_shimura.algebraic_root_homomorphisms
-/
theorem exists_normalized_algebraicRootHom
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (α : CharacterGroup R T)
    (hα : let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (T).X.hom := hT.smooth
      let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
      α ≠ (0 : T ⟶ 𝔾ₘ R) ∧
        ∃ X : 𝔤, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T).X.left P.arrow.hom.hom.left α X) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T).X.hom := hT.smooth
    let i : (S ⟶ (T).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    ∀ c₀ : CocharacterGroup R T, IsAlgebraicCoroot P.arrow α c₀ →
      ∃ φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤,
        φ ≠ 0 ∧
        @Eq (E G) (φ sl2H)
          (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c₀ ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ)) ∧
        (∀ v : 𝔞₀, LieAlgebra.ad ℝ 𝔤 (mfderiv (Chart T) (Chart G) i 1 v) (φ sl2E) =
          mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ)) 1 v • φ sl2E) ∧
        ∀ X, φ (sl2NegativeTranspose X) = mfderiv (Chart G) (Chart G) θ 1 (φ X) := by
  let smoothG : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let affineT : IsAffine (T).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T).X.hom := hT.smooth
  let smoothT : Smooth ((T).X.left ↘ Spec R) := hT.smooth
  let algebraicG : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  dsimp only
  intro c₀ hc₀
  obtain ⟨n, c, hLie, hj, _, _, eG, eA, dθ, _, heA, hdθ, hinv, hpos, hrad, hneg,
    hCartan, htri, hroots, _, _⟩ :=
    exists_splitCartan_lie_comparison (W := E G) G P hP hT ϑ hϑ θ hθ B hA hc
  let := c
  let := hLie
  let := hrad
  let := hCartan
  let := htri
  let a := (LieGroups.homLieHom (borelThetaIntersection θ B).subtype hj).range
  let e : 𝔞₀ ≃ₗ[ℝ] a := eA.toLinearEquiv
  let ψ (x : a) : ℝ := mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ))
    (1 : S ⟶ (T).X) (e.symm x)
  have hψ : ψ ≠ 0 ∧ LieAlgebra.rootSpace a ψ ≠ ⊥ := hroots.mapsTo hα
  let weight : LieModule.Weight ℝ a 𝔤 := ⟨ψ, hψ.2⟩
  have hweight : weight.IsNonZero := by
    change ψ ≠ 0
    exact hψ.1
  let αLie : a.root := ⟨weight, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweight⟩⟩
  have hαLie (v : 𝔞₀) : @Eq ℝ (αLie.1 (e v))
      (mfderiv (Chart T) 𝓘(ℝ, ℝ) (characterRealUnit α) (1 : S ⟶ (T).X) v) := by
    change @Eq ℝ (mvfderiv (Chart T) (fun t ↦ (characterRealUnit α t : ℝ))
      (1 : S ⟶ (T).X) (e.symm (e v))) _
    rw [e.symm_apply_apply]
    exact characterRealValue_mvfderiv_eq_mfderiv T α v
  let f := ϑ.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hθs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap f from funext hθ]
    exact contMDiff_realPointsMap G.X.left f
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hθsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (S ⟶ G.X) → (S ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hθinv x).symm))]
    exact hθs
  have hθder : mulAutDifferential θ hθs hθsi = dθ :=
    LieEquiv.ext fun x ↦ (hdθ x).symm
  let : IsKilling ℝ D := isKilling_derivedSeries
  have hcart : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hθs hθsi)) := by
    rw [hθder]
    exact ⟨hinv, hpos⟩
  have hneg' (x : a) : mulAutDifferential θ hθs hθsi (x : 𝔤) = -(x : 𝔤) := by
    rw [hθder]
    exact hneg x
  let : TopologicalSpace (points ℝ G.X.left ℝ) := rootHomTopology G
  let : ChartedSpace (E G) (points ℝ G.X.left ℝ) := rootHomCharts G
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := rootHomLieGroup G
  let : FiniteDimensional ℝ (GroupLieAlgebra (Chart G) (points ℝ G.X.left ℝ)) := by
    change FiniteDimensional ℝ (E G)
    infer_instance
  let compareScheme := @normalizedRootHom_of_comparison
    (T).X.left G.X.left
    (rootHomOver T) (rootHomOver G) (rootHomGroup T)
    algebraicG affineT smoothT smoothG
  let compareReductive := @compareScheme hrad
  let compare := @compareReductive a hCartan htri
  let compareTorus := @compare hT P.arrow hP.1 e heA
  let compareCartan := compareTorus θ hθs hθsi hcart hneg'
  obtain ⟨φ, hφ, hH, hE, hτ⟩ := compareCartan α
    ⟨weight, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hweight⟩⟩ hαLie c₀ hc₀
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · convert hH using 1
    rfl
  · intro v
    have hE' : φ sl2E ∈ LieModule.weightSpace 𝔤 (αLie.1 : a → ℝ) := hE
    have hv := (LieModule.mem_weightSpace (M := 𝔤) (αLie.1 : a → ℝ) (φ sl2E : 𝔤)).mp hE' (e v)
    change LieAlgebra.ad ℝ 𝔤 (eA v : 𝔤) (φ sl2E) = ψ (e v) • (φ sl2E : 𝔤) at hv
    rw [heA] at hv
    simp only [ψ, e.symm_apply_apply] at hv
    convert hv using 1
    rfl
  · intro X
    exact hτ X

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency true in
/-- Every prescribed normalized Lie homomorphism has a unique smooth integration.
Its restriction to all nonzero real diagonal parameters is the original cocharacter,
and it has a unique smooth lift from every connected smooth source double cover.

Blueprint: unitary_shimura.algebraic_root_homomorphisms
-/
theorem exists_algebraicRootIntegration_and_unique_lift
    (c₀ : CocharacterGroup R T) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hd : @Eq (E G) (φ sl2H)
      (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c₀ ≫ P.arrow)) (1 : ℝˣ) (1 : ℝ))) :
    ∃ Φ : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X),
      (ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ Φ ∧
        ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) Φ 1 X = φ (sl2TangentLieEquiv X)) ∧
      (∀ Ψ : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X),
        (ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ Ψ ∧
          ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
            mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) Ψ 1 X = φ (sl2TangentLieEquiv X)) →
        Ψ = Φ) ∧
      (∀ x : ℝˣ, Φ (Matrix.SpecialLinearGroup.diag2 (x : ℝ) x.ne_zero) =
        cocharacterRealMap (c₀ ≫ P.arrow) x) ∧
      ∀ {U V WU WV : Type*}
        [Group U] [TopologicalSpace U] [T2Space U] [ConnectedSpace U]
        [Group V] [TopologicalSpace V] [T2Space V]
        [NormedAddCommGroup WU] [NormedSpace ℝ WU] [FiniteDimensional ℝ WU]
        [NormedAddCommGroup WV] [NormedSpace ℝ WV] [FiniteDimensional ℝ WV]
        [ChartedSpace WU U] [LieGroup 𝓘(ℝ, WU) ∞ U]
        [ChartedSpace WV V] [LieGroup 𝓘(ℝ, WV) ∞ V]
        (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
        (_hq : IsLieGroupDoubleCover (IG := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, WU)) q)
        (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) V)
        (_hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, WV)) C),
      ∃! F : U →* V, ContMDiff 𝓘(ℝ, WU) 𝓘(ℝ, WV) ∞ F ∧
        C.proj.comp F = Φ.comp q.proj := by
  let algebraicG : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := rootHomTopology G
  let : ChartedSpace (E G) (points ℝ G.X.left ℝ) := rootHomCharts G
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := rootHomLieGroup G
  obtain ⟨Φ, ⟨hΦ, hdΦ⟩, hu⟩ := existsUnique_rankOneHom_of_algebraicGroup G.X.left φ
  refine ⟨Φ, ⟨hΦ, hdΦ⟩, hu, ?_, ?_⟩
  · exact map_diag2_eq_cocharacter_of_differential G.X.left (c₀ ≫ P.arrow)
      φ Φ hΦ hdΦ hd.symm
  · intro U V WU WV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq C hC
    exact existsUnique_smooth_connectedRankOneCoverLift q hq C hC Φ hΦ

end OriginalRoot

end Langlands.RealCoveringGroups
