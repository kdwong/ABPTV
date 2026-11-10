import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoverIdentityRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactConstituentLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedTorusCompactRoots

/-!
# Highest-weight characterization of the original compact-type level

Home node: unitary_shimura.highest_weight_level.
The original algebraic group, central double cover, every original normalized root family,
prescribed maximal torus and arbitrary identity-component constituent are retained.
The literal coroot set is componentwise, with strict shortness and both exceptions.
Draft: verification is deferred until the complete proof body is written.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)
variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom]
  [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]
  [GeometricallyConnected G.X.hom] [HasCentralRadical ℝ (Tangent G)]
  (θ : MulAut (SR ⟶ G.X))
local notation "T" => (P : Grp (Over (Spec RR)))
local notation "j" => P.arrow.hom.hom
local notation "TR" => subgroupSchemePoints G P SR
local notation "KC" => cartanFixedSubgroup θ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

/-- Focused application of the accepted original compact-Cartan component theorem. -/
private theorem compact_cartan_meet_application
    {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (cartanFixedSubgroup θ)]
    [LieGroup IK ∞ (cartanFixedSubgroup θ)] [hKC : CompactSpace (cartanFixedSubgroup θ)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G))
    (hab : ∀ x y : a, ⁅(x : Tangent G), (y : Tangent G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → KC)
    (hφ : ∀ i : a.root, IsNormalizedRootHom (C := ↥KC) (IG := Chart G) (IC := IK)
      a (KC).subtype θ hs hi i (φ i))
    (hγ : ∀ i : a.root, IsNormalizedRootRotation (K := ↥KC) (IG := Chart G) (IK := IK)
      (KC).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i))
    (hdf : ∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f i) 1 v = φ i (sl2TangentLieEquiv v))
    (χ : a.root → CharacterGroup RR T)
    (hχ : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (T).X.left (j).left (χ i) (φ i sl2E))
    (hχall : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left ξ X) →
          ∃ i, χ i = ξ)
    (hdχ : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v)) :
    ∀ x : SR ⟶ G.X, ∃ m : ↥(KC ⊓ TR), (m : SR ⟶ G.X) ∈ connectedComponent x := by
  exact (exists_original_compactCartan_mem_connectedComponent G P θ
    hP hT ϑ hϑ hreal hc hs hi a eA heA ha hab φ rot hφ hγ f hf hdf χ hχ hχall hdχ).1

end Langlands.RealCoveringGroups
end

noncomputable section
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance originalCompactHighestWeightRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := originalPseudosphericalSmoothness

attribute [local instance] LieRing.ofAssociativeRing

attribute [local instance] originalPseudosphericalOver originalPseudosphericalGrp
  originalPseudosphericalSmooth originalPseudosphericalTopology originalPseudosphericalChartedSpace
  originalPseudosphericalLieGroup originalPseudosphericalT2Space originalPseudosphericalSmoothness
  originalPseudosphericalAlgClosure
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

local notation "R" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
  (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (SR ⟶ G.X))
  (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (Borel : Subgroup (SR ⟶ G.X))
  (hA : borelThetaIntersection θ Borel = subgroupSchemePoints G P SR)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E W₀ : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [ChartedSpace W₀ E] [LieGroup 𝓘(ℝ, W₀) ∞ E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (SR ⟶ G.X) E)
  (hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, W₀)) C)

local notation "A₀" => borelThetaIntersection θ Borel
local notation "K" => cartanFixedSubgroup θ
local notation "Kt" => C.preimage K
local notation "M₀" => compactCartanIntersection θ Borel
local notation "𝔤" => GroupLieAlgebra (Chart G) (SR ⟶ G.X)

local instance originalCompactHighestWeightFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ (Model G)
  exact FiniteDimensional.finiteDimensional_pi («K» := ℝ)
    («ι» := Fin (realPointsDimension G.X.left))

local instance originalCompactHighestWeightGroupLieAlgebraFinite
    {F : Type*} {M : Type*} {H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [hF : FiniteDimensional ℝ F]
    [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
    [Group H] [TopologicalSpace H] [ChartedSpace M H] [LieGroup I ∞ H] :
    FiniteDimensional ℝ (GroupLieAlgebra I H) := by
  change FiniteDimensional ℝ F
  exact hF

private theorem reductive_cartan_bracket_eq_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (X Y : a) : ⁅(X : L), (Y : L)⁆ = 0 := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let aD := a.comap D.incl
  let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  have hz (Z : L) (hZ : Z ∈ center ℝ L) (U : L) : ⁅Z, U⁆ = 0 := by
    rw [← lie_skew, (mem_maxTrivSubmodule ℝ L L Z).mp hZ U, neg_zero]
  obtain ⟨Z, hZ, U, hU, hX⟩ :=
    Langlands.RootData.exists_mem_center_add_mem_cartan_comap a D center_sup_derived_toSubmodule X
  obtain ⟨Z', hZ', U', hU', hY⟩ :=
    Langlands.RootData.exists_mem_center_add_mem_cartan_comap a D center_sup_derived_toSubmodule Y
  rw [hX, hY, add_lie, hz Z hZ, zero_add, lie_add,
    ← lie_skew (U : L) Z', hz Z' hZ', neg_zero, zero_add]
  exact congrArg (fun H : aD ↦ ((H : D) : L))
    (trivial_lie_zero aD aD (⟨U, hU⟩ : aD) (⟨U', hU'⟩ : aD))

set_option maxHeartbeats 2000000 in
include hP hT hϑ hreal hA hc hC in
/-- ABPTV Lemma 4.18 for the original split algebraic group and its original
central double cover. The criterion uses every original normalized family,
every prescribed compact positive base and every irreducible identity-component
constituent of the original compact type.

Blueprint: unitary_shimura.highest_weight_level
-/
theorem exists_original_compact_type_highestWeight_level :
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A₀)
      (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A₀) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C Borel K M₀ θ hs hsi a φ rot) (hRad : HasCentralRadical ℝ 𝔤),
            let := hRad
            ∃ hCartan : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hsi)),
              let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W₀) ∞
              let S := Subgroup.connectedComponentOfOne Kt
              let : LocallyConnectedSpace Kt := ChartedSpace.locallyConnectedSpace (Fin nK → ℝ) Kt
              let : Fact (IsOpen (S : Set Kt)) := ⟨isOpen_connectedComponent⟩
              let p := (C.proj.comp (Kt).subtype).comp S.subtype
              ∃ hp : ContMDiff IK (Chart G) ∞ p,
                let d := LieGroups.homLieHom p hp
                ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
                  [IsScalarTower ℝ ℂ V] (hV : Module.Finite ℂ V)
                  («μ» : Representation ℂ Kt V) [Representation.IsIrreducible «μ»]
                  (hμ : IsSmoothFiniteRepresentation (I := IK) hV «μ»),
                ∀ {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
                  [FiniteDimensional ℝ ET] [TopologicalSpace HT]
                  (IT : ModelWithCorners ℝ ET HT) [IT.Boundaryless]
                  (T : Subgroup S) [ChartedSpace HT T] [LieGroup IT ∞ T]
                  (hiT : ContMDiff IT IK ∞ T.subtype)
                  (hconn : IsConnected (T : Set S))
                  (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
                  (hmax : ∀ Q : Subgroup S, T ≤ Q → IsClosed (Q : Set S) →
                    IsConnected (Q : Set S) →
                    (∀ x ∈ Q, ∀ y ∈ Q, Commute x y) → Q = T)
                  (b : LieSubalgebra ℝ 𝔤) [b.IsCartanSubalgebra]
                  (hbStable : ∀ X ∈ b, mulAutDifferential θ hs hsi X ∈ b)
                  (hTorus : b.comap d = (LieGroups.homLieHom T.subtype hiT).range),
                  let B := complexifiedLieSubalgebra (b.comap d)
                  ∃ hB : B.IsCartanSubalgebra,
                    let := hB
                    let DC := derivedSeries ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK S) 1
                    let B' := B.comap DC.incl
                    let rootSpan := Submodule.span ℂ
                      (Set.range fun β : B.root ↦ (β.1 : Dual ℂ B))
                    ∃ Pκ : RootPairing B.root ℂ rootSpan B',
                      Pκ.IsRootSystem ∧ Pκ.IsCrystallographic ∧ Pκ.IsReduced ∧
                      (∀ β : B.root, (Pκ.root β : Dual ℂ B) = (β.1 : Dual ℂ B)) ∧
                      ∀ Δ : Pκ.Base, ∃ H₀ : B,
                        (∀ β : B.root, β.1 H₀ = (Δ.height β : ℂ)) ∧
                        ∀ {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
                          [IsScalarTower ℝ ℂ U] [Nontrivial U] (hU : Module.Finite ℂ U)
                          (σ : Representation ℂ S U) [Representation.IsIrreducible σ]
                          (hσ : IsSmoothFiniteRepresentation (I := IK) hU σ)
                          (j : σ.IntertwiningMap («μ».comp S.subtype)), Function.Injective j →
                          let dσ := complexifiedFiniteRepresentationLieHom hU σ hσ
                          let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra IK S) U :=
                            LieRingModule.compLieHom U dσ
                          let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK S) U :=
                            LieModule.compLieHom U dσ
                          ∀ (highest : Dual ℂ B) (v : U),
                            IsHighestWeightVector B (positiveRootSubalgebra B H₀) highest v →
                            ∀ k : ℝ, 0 ≤ k →
                              ∀ (ψ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
                                (rot' : a.root → ℝ → Kt)
                                (hR' : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                                  C Borel K M₀ θ hs hsi a ψ rot'),
                              (HasRepresentationLevelAtMost hV «μ» hμ (compactRootVectors hR') k ↔
                                ∀ X : B,
                                  d.toLinearMap.baseChange ℂ
                                    (X : ℂ ⊗[ℝ] GroupLieAlgebra IK S) ∈
                                      reductiveLevelCorootSet (mulAutDifferential θ hs hsi) hCartan b →
                                  (highest X).re ≤ k) ∧
                              ∀ X : B,
                                d.toLinearMap.baseChange ℂ
                                  (X : ℂ ⊗[ℝ] GroupLieAlgebra IK S) ∈
                                    reductiveLevelCorootSet (mulAutDifferential θ hs hsi) hCartan b →
                                ∃ n : ℤ, highest X = (n : ℂ) / 2 := by
  classical
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected G.X.hom :=
    inferInstanceAs (GeometricallyConnected (G.X.left ↘ Spec R))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (P : Grp (Over (Spec R))).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over (Spec R))).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W₀) ∞
  have hpC : IsCoveringMap (C.proj : E → (SR ⟶ G.X)) := hC.isTopologicalDoubleCover
  have rd0 :=
    exists_original_pseudospherical_root_data G P hP hT ϑ hϑ θ hreal Borel hA hc C hC
  obtain ⟨nA, rd1⟩ := rd0
  obtain ⟨nK, rd2⟩ := rd1
  obtain ⟨cA, rd3⟩ := rd2
  letI : ChartedSpace (Fin nA → ℝ) A₀ := cA
  obtain ⟨cK, rd4⟩ := rd3
  letI : ChartedSpace (Fin nK → ℝ) Kt := cK
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  obtain ⟨hLA, rd5⟩ := rd4
  letI : LieGroup IA ∞ A₀ := hLA
  obtain ⟨hLK, rd6⟩ := rd5
  letI : LieGroup IK ∞ Kt := hLK
  obtain ⟨hcomp, rd7⟩ := rd6
  letI : CompactSpace Kt := hcomp
  obtain ⟨a, rd8⟩ := rd7
  obtain ⟨ha, rd9⟩ := rd8
  letI : a.IsCartanSubalgebra := ha
  obtain ⟨hs, rd10⟩ := rd9
  obtain ⟨hsi, rd11⟩ := rd10
  obtain ⟨eA, rd12⟩ := rd11
  have hproj : ContMDiff IK (Chart G) ∞ (C.proj.comp (Kt).subtype) := rd12.1
  have hRad : HasCentralRadical ℝ 𝔤 := rd12.2.1
  letI : HasCentralRadical ℝ 𝔤 := hRad
  have hPos := rd12.2.2.1
  have hneg := rd12.2.2.2.1
  have heA := rd12.2.2.2.2.1
  have rd13 := rd12.2.2.2.2.2
  obtain ⟨φ, rd14⟩ := rd13
  obtain ⟨rot, rd15⟩ := rd14
  obtain ⟨χ, rd16⟩ := rd15
  obtain ⟨cor, rd17⟩ := rd16
  obtain ⟨f, rd18⟩ := rd17
  obtain ⟨F, rd19⟩ := rd18
  have hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
      C Borel K M₀ θ hs hsi a φ rot := rd19.1
  let := hR.2.2.2.2.1
  have hχ := rd19.2.1
  have hχall := rd19.2.2.1
  have hdχ := rd19.2.2.2.1
  have hcor := rd19.2.2.2.2.1
  have hdcor := rd19.2.2.2.2.2.1
  have hf := rd19.2.2.2.2.2.2.1
  have hdf := rd19.2.2.2.2.2.2.2.1
  have hF := rd19.2.2.2.2.2.2.2.2.1
  have hprojF := rd19.2.2.2.2.2.2.2.2.2
  let θL := mulAutDifferential θ hs hsi
  have hInv : Function.Involutive θL := by
    intro X
    exact mfderiv_one_involutive θ hs hR.2.2.1 X
  have hCartan : IsCartanInvolution (derivedLieEquiv θL) := by
    refine ⟨?_, hPos⟩
    intro X
    exact Subtype.ext (hInv X)
  let S := Subgroup.connectedComponentOfOne Kt
  let : LocallyConnectedSpace Kt := ChartedSpace.locallyConnectedSpace (Fin nK → ℝ) Kt
  let : Fact (IsOpen (S : Set Kt)) := ⟨isOpen_connectedComponent⟩
  let : ChartedSpace (Fin nK → ℝ) S := openSubgroupChartedSpace S
  let : LieGroup IK ∞ S := openSubgroupLieGroup IK S
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : CompactSpace S := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let p := (C.proj.comp (Kt).subtype).comp S.subtype
  have hip0 :=
    original_cover_identity_projection
      (EG := Model G) (HG := Model G) (G := (SR ⟶ G.X)) (E := E)
      (EK := Fin nK → ℝ) (HK := Fin nK → ℝ)
      (IG := Chart G) (IK := IK) θ C hs hsi hpC hproj
  have hps : ContMDiff IK (Chart G) ∞ p := hip0.1
  have hker : Finite p.ker := hip0.2.1
  have hrange :
      LinearMap.range (LieGroups.homLieHom p hps).toLinearMap =
        (fixedLieSubalgebra θL).toSubmodule := hip0.2.2
  let : Finite p.ker := hker
  let d := LieGroups.homLieHom p hps
  have hd : Function.Injective d := injective_mfderiv_of_finite_ker p hps
  have hpf (k : S) : θ (p k) = p k :=
    (mem_cartanFixedSubgroup θ (p k)).mp (show p k ∈ K from (k : Kt).property)
  have hZ := neg_on_center_of_neg_on_cartan θL a hneg
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  have kbf0 := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hreal
  obtain ⟨nKb, kbf1⟩ := kbf0
  obtain ⟨cKb, kbf2⟩ := kbf1
  letI : ChartedSpace (Fin nKb → ℝ) K := cKb
  have hLKb : LieGroup 𝓘(ℝ, Fin nKb → ℝ) ∞ K := kbf2.1
  letI : LieGroup 𝓘(ℝ, Fin nKb → ℝ) ∞ K := hLKb
  have hk : ContMDiff 𝓘(ℝ, Fin nKb → ℝ) (Chart G) ∞ (K).subtype := kbf2.2.1
  let IKb := 𝓘(ℝ, Fin nKb → ℝ)
  let : LocallyPathConnectedSpace K := ChartedSpace.locallyPathConnectedSpace (Fin nKb → ℝ) K
  let : Finite (K).subtype.ker := by
    rw [(K).subtype.ker_eq_bot_iff.mpr Subtype.val_injective]
    infer_instance
  have hφ₀ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hrKb := range_mfderiv_cartanFixedSubgroup θ hs hsi hk
  have hφKb (α : a.root) : IsNormalizedRootHom (IG := Chart G) (IC := IKb)
      a (K).subtype θ hs hsi α (φ α) := by
    refine ⟨hk, (hφ₀ α).2.1, (hφ₀ α).2.2.1, (hφ₀ α).2.2.2.1, ?_,
      (hφ₀ α).2.2.2.2.2⟩
    rw [hrKb]
    exact (mem_fixedLieSubalgebra θL _).mpr (normalizedRootGenerator_cartan_fixed (hφ₀ α))
  let rotKb (α : a.root) :=
    (exists_unique_normalizedRootRotation a (K).subtype θ hs hsi α (φ α) (hφKb α)).choose
  have hrotKb (α : a.root) : IsNormalizedRootRotation (IG := Chart G) (IK := IKb)
      (K).subtype (φ α) (rotKb α) :=
    (exists_unique_normalizedRootRotation a (K).subtype θ hs hsi α (φ α) (hφKb α)).choose_spec.1
  have habA (X Y : a) : ⁅(X : 𝔤), (Y : 𝔤)⁆ = 0 := reductive_cartan_bracket_eq_zero a X Y
  have hmeet : ∀ x : SR ⟶ G.X,
      ∃ m : ↥(K ⊓ subgroupSchemePoints G P SR),
        (m : SR ⟶ G.X) ∈ connectedComponent x :=
    compact_cartan_meet_application G P θ
      (EK := Fin nKb → ℝ) (HK := Fin nKb → ℝ) (IK := IKb)
      hP hT ϑ hϑ hreal hc hs hsi a eA heA hneg
      habA φ rotKb hφKb hrotKb f hf hdf χ hχ hχall hdχ
  have hM (k : K) : ∃ m : M₀, (m : SR ⟶ G.X) ∈ connectedComponent (k : SR ⟶ G.X) := by
    obtain ⟨m, hm⟩ := hmeet (k : SR ⟶ G.X)
    have hmA : (m : SR ⟶ G.X) ∈ A₀ := hA.symm ▸ m.property.2
    have hmM : (m : SR ⟶ G.X) ∈ M₀ := by
      rw [compactCartanIntersection_eq]
      exact ⟨hmA.1, m.property.1⟩
    exact ⟨⟨m, hmM⟩, hm⟩
  have hK₀ := (cartanFixedSubgroup_connectedComponent_of_compact_realForm
    G ϑ hϑ θ hreal hc).2
  let J : (SR ⟶ (P : Grp (Over (Spec R))).X) →* (SR ⟶ G.X) :=
    ((yonedaGrp.map P.arrow).app (op SR)).hom
  have hAcomm (x y : A₀) : Commute (x : SR ⟶ G.X) (y : SR ⟶ G.X) := by
    have hrangeA : A₀ = J.range := hA
    obtain ⟨u, hu⟩ := (show (x : SR ⟶ G.X) ∈ J.range from hrangeA ▸ x.property)
    obtain ⟨v, hv⟩ := (show (y : SR ⟶ G.X) ∈ J.range from hrangeA ▸ y.property)
    rw [← hu, ← hv]
    exact (show Commute u v from realPoints_mul_comm (P : Grp (Over (Spec R))) hT u v).map J
  have fcm0 :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc
      (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
        (isDomain_complexification_of_geometricallyConnected G.X.left))
  obtain ⟨n, fcm1⟩ := fcm0
  obtain ⟨F₀, fcm2⟩ := fcm1
  obtain ⟨Q, fcm3⟩ := fcm2
  have hρc : @Continuous _ _ (realPointsTopology G.X.left) inferInstance
      ((MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n F₀)) :=
    fcm3.2.1
  have hρi : Function.Injective
      ((MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n F₀)) :=
    fcm3.2.2.1
  let RMat := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace RMat := FiniteDimensional.complete ℝ RMat
  let ρ : (SR ⟶ G.X) →* RMatˣ :=
    (MulAut.conj Q).toMonoidHom.comp (generalLinearRealPointHom G.X.left n F₀)
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, RMat) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let fS := ρ.comp p
  have hfS : ContMDiff IK 𝓘(ℝ, RMat) ∞ fS := hρ.comp hps
  let : Finite fS.ker := by
    rw [show fS = ρ.comp p from rfl, MonoidHom.ker_comp_of_injective p ρ hρi]
    infer_instance
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, hRad,
    hCartan, hps, ?_⟩
  change ∀ {V : Type _} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (hV : Module.Finite ℂ V)
    («μ» : Representation ℂ Kt V) [Representation.IsIrreducible «μ»]
    (hμ : IsSmoothFiniteRepresentation (I := IK) hV «μ»), _
  intro V _ _ _ _ hV «μ» hIrredμ hμ
  have ncc0 :=
    hasRepresentationLevelAtMost_iff_of_normalized_compact_constituent
      (IG := Chart G)
      (EK := Fin nK → ℝ) (HK := Fin nK → ℝ) (IK := IK)
      (EA := Fin nA → ℝ) (HA := Fin nA → ℝ) (IA := IA)
      hR hpC hproj hneg hAcomm hM hK₀ f hf hdf hV «μ» hμ
  obtain ⟨δ, ncc1⟩ := ncc0
  obtain ⟨hδ₀, ncc2⟩ := ncc1
  have hδ : ∀ (α : a.root) (t : ℝ), (δ α t : Kt) = rot α t := ncc2.1
  have hδs : ∀ α : a.root, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (δ α) := ncc2.2.1
  have hδnorm (α : a.root) : IsNormalizedRootRotation (IG := Chart G) (IK := IK)
      p (φ α) (δ α) :=
    (normalized_root_rotation_on_original_identity_component θ C (φ α) (rot α)
      (hR.2.2.2.2.2 α).2.1 (δ α) (hδ α) (hδs α)).1
  have hδmul (α : a.root) (s t : ℝ) : δ α (s + t) = δ α s * δ α t :=
    (hδnorm α).2.2.1 s t
  have hδperiod (α : a.root) : δ α (4 * Real.pi) = 1 := by
    apply Subtype.ext
    rw [hδ α]
    exact (hR.2.2.2.2.2 α).2.1.four_pi_of_integrates C hpC K hproj (f α) (hf α) (hdf α)
  have hδproject (α : a.root) : LieGroups.homLieDifferential (I := IK) (J := Chart G) p
      (rootCompactGenerator (I := IK) (δ α) (hδ₀ α)) = normalizedRootGenerator (φ α) :=
    (hδnorm α).mfderiv_rootCompactGenerator hps
  intro ET HT _ _ _ _ IT _ T _ _ hiT hconn hab hmax b _ hbStable hTorus
  have hcent := fixedPart_centralizes_iff_mem_of_prescribed_maximal_torus
    fS hfS T hiT hconn hab hmax θL hZ d hd hrange b hTorus
  have hCartanCompact := isCartanSubalgebra_comap_of_prescribed_maximal_torus
    fS hfS T hiT hconn hab hmax θL hZ d hd hrange b hTorus hCartan
  let B := complexifiedLieSubalgebra (b.comap d)
  let : (b.comap d).IsCartanSubalgebra := hCartanCompact
  let hB : B.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  let := hB
  have pct0 :=
    exists_compact_rootSystem_of_prescribed_maximal_torus
      fS hfS T hiT hconn hab hmax θL hZ d hd hrange b hTorus hCartan
  obtain ⟨Pκ, pct1⟩ := pct0
  have hPκ : Pκ.IsRootSystem := pct1.1
  have hCrystal : Pκ.IsCrystallographic := pct1.2.1
  have hReduced : Pκ.IsReduced := pct1.2.2.1
  have hroot : ∀ β : B.root, (Pκ.root β : Dual ℂ B) = (β.1 : Dual ℂ B) :=
    pct1.2.2.2.1
  have hbase : ∀ Δ : Pκ.Base, ∃ H₀ : B,
      (∀ β : B.root, β.1 H₀ = (Δ.height β : ℂ)) ∧
      (∀ β : B.root, (β.1 H₀).im = 0 ∧ β.1 H₀ ≠ 0) ∧
      ∀ β : B.root, Δ.IsPos β ↔ 0 < (β.1 H₀).re := pct1.2.2.2.2
  refine ⟨hB, Pκ, hPκ, hCrystal, hReduced, hroot, ?_⟩
  intro Δ
  have pbh0 := hbase Δ
  obtain ⟨H₀, pbh1⟩ := pbh0
  have hheight : ∀ β : B.root, β.1 H₀ = (Δ.height β : ℂ) := pbh1.1
  refine ⟨H₀, hheight, ?_⟩
  intro U _ _ _ _ _ hU σ hIrredσ hσ j hj
  let dσ := complexifiedFiniteRepresentationLieHom hU σ hσ
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra IK S) U := LieRingModule.compLieHom U dσ
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IK S) U := LieModule.compLieHom U dσ
  change ∀ (highest : Dual ℂ B) (v : U), _
  intro highest v hv k hk ψ rot' hR'
  have hconnected := hasRepresentationLevelAtMost_iff_original_reductive_highestWeight
    (IG := Chart G) (IK := IK) (G := (SR ⟶ G.X)) («K» := S) (A := RMat) (V := U)
    p hps ρ hρ hρi θ hs hsi hpf hrange hCartan a hneg φ
      (fun α ↦ (hφ₀ α).2.1) (fun α ↦ (hφ₀ α).2.2.2.1)
      (fun α ↦ (hφ₀ α).2.2.2.2.2) b hbStable hcent
      δ hδs hδ₀ hδmul hδperiod hδproject hU σ hσ Pκ Δ H₀ hheight highest v hv k hk
  let pK := C.proj.comp (Kt).subtype
  let : Finite pK.ker := preimage_proj_comp_ker_finite C K
  have hdK : Function.Injective (LieGroups.homLieHom pK hproj) :=
    injective_mfderiv_of_finite_ker pK hproj
  have hsign (α : a.root) : compactRootVectors hR' α = compactRootVectors hR α ∨
      compactRootVectors hR' α = -compactRootVectors hR α := by
    let hψ₀ := (hR'.2.2.2.2.2 α).1
    have hpR : (LieGroups.homLieHom pK hproj) (compactRootVectors hR α) =
        normalizedRootGenerator (φ α) :=
      (hR.2.2.2.2.2 α).2.1.mfderiv_rootCompactGenerator hproj
    have hpR' : (LieGroups.homLieHom pK hproj) (compactRootVectors hR' α) =
        normalizedRootGenerator (ψ α) :=
      (hR'.2.2.2.2.2 α).2.1.mfderiv_rootCompactGenerator hproj
    rcases ambient_cartan_root_generator_eq_or_eq_neg a θL hneg α (φ α) (ψ α)
      (hφ₀ α).2.1 hψ₀.2.1 (hφ₀ α).2.2.2.1 hψ₀.2.2.2.1
      (hφ₀ α).2.2.2.2.2 hψ₀.2.2.2.2.2 with h | h
    · left
      apply hdK
      simpa only [hpR, hpR'] using h
    · right
      apply hdK
      simpa only [map_neg, hpR, hpR'] using h
  have hnormal := hasRepresentationLevelAtMost_iff_of_sign hV «μ» hμ
    (compactRootVectors hR) (compactRootVectors hR') k hsign
  exact ⟨hnormal.symm.trans ((ncc2.2.2 (W := U) hU σ hσ j hj k).trans hconnected.1), hconnected.2⟩

end Langlands.RealCoveringGroups
