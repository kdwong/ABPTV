import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalBasedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanNormalizerApplication
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalLemma1210

/-! Table 6 on the original connected nonlinear type B cover.

These constructions supply the type B case of Proposition 12.11.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal LieModule
open RealCoveringGroup RootPairing Representation Matrix CliffordAlgebra
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "V" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "J" G:arg => 𝓘(ℝ, V G)
local notation "Lie[" G "]" => GroupLieAlgebra (J G) (S ⟶ Grp.X G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)
  (B₀ : Subobject G)

private local instance : FiniteDimensional ℝ Lie[G] := inferInstanceAs (FiniteDimensional ℝ (V G))
private local instance : IsAlgebraicGroup G.X.left (Spec R) :=
  { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : Module ℝ δ :=
  Module.restrictScalars ℝ ℂ δ
private local instance {H : Type*} [Group H] (δ : FDRep ℂ H) : IsScalarTower ℝ ℂ δ :=
  IsScalarTower.restrictScalars ℝ ℂ δ

local notation "B" => subgroupSchemePoints G B₀ S
local notation "A" => borelThetaIntersection θ B
local notation "M" => compactCartanIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Ac" => C.preimage A
local notation "Mc" => C.preimage M
local notation "Kc" => C.preimage K
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "W" => ↥N ⧸ (Ac).subgroupOf N

variable {n : ℕ}

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 18000000 in
/-- The original Lemma 12.10 gives the type B equality of petite Weyl
constituents for every original genuine pseudospherical inducing type. -/
theorem exists_original_typeB_petiteWeylConstituents
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (eB : typeB (Fin (n + 2)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    OriginalCoveredPetiteConstituentEquality G θ C B₀ := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  letI : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  letI : LieAlgebra.IsSimple ℝ Lie[G] :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G
      (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple) ϑ hϑ θ hθ hc
  obtain ⟨P, hP, hT, hPB, hPθ⟩ := exists_original_compatible_splitMaximalTorus G
    (show IsGeometricallyAlmostSimple ℝ ℂ G from hG.isGeometricallyAlmostSimple)
    (show HasSplitMaximalTorus ℝ ℂ G from hG.hasSplitMaximalTorus) B₀ hB ϑ hϑ θ hθ hc
  have hA : A = subgroupSchemePoints G P S :=
    borelThetaIntersection_geometricBorel_eq_stable_splitTorus G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hPθ
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hCompact, _, hProj, a, ha, hs, hi, hCartan, hNeg,
      φ, rot, f, κ, hR, hf, hdf, _, _, _, eA, χ, heA, hχ, _, hχd, hκd⟩ :=
    exists_normalized_family_on_splitCartan G P hP hT ϑ hϑ θ hθ B hA hc C hp
  letI := cA
  letI := cK
  letI := hLA
  letI := hLK
  letI := hCompact
  letI := ha
  letI := hR.2.2.2.2.1
  obtain ⟨n₀, c₀, hL₀, hK, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hθ
  letI := c₀
  letI := hL₀
  let Qₗ := QuadraticMap.weightedSumSquares ℝ (fun _ : Unit ⊕ Fin (n + 2) ↦ (1 : ℝ))
  let Qr := QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 2) ↦ (-1 : ℝ))
  letI : TopologicalSpace (CliffordAlgebra Qₗ) := moduleTopology ℝ _
  letI : TopologicalSpace (CliffordAlgebra Qr) := moduleTopology ℝ _
  letI : IsModuleTopology ℝ (CliffordAlgebra Qₗ) := ⟨rfl⟩
  letI : IsModuleTopology ℝ (CliffordAlgebra Qr) := ⟨rfl⟩
  letI : IsTopologicalGroup (spinGroup Qₗ) := isTopologicalGroup_spinGroup Qₗ
  letI : IsTopologicalGroup (spinGroup Qr) := isTopologicalGroup_spinGroup Qr
  letI : PathConnectedSpace (spinGroup Qₗ) :=
    pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl) (by simp <;> omega)
  letI : PathConnectedSpace (spinGroup Qr) :=
    pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl) (by simp <;> omega)
  letI : ConnectedSpace Kc :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  letI : IsKilling ℝ (typeB (Fin (n + 2)) ℝ) := isKilling_typeB
  have hn : 1 ≤ n + 1 := by omega
  obtain ⟨CL, CR, hpL, hpR, hT2L, hT2R, _, _, hzR, hProjR,
    F, hF, d, x, r, c, e, α₀, dN, u, m, _, _, hd, hdθ, hx, hr, _, _, hBlock,
    hMem, hDir, he, _, _, _, hdN, hker, hu, hm, _, _, _, _, _, _, hFinM, _, _, hTable⟩ :=
    exists_original_typeB_lemma1210 G C hp ϑ hϑ θ hθ hc hs hi B
      P hP.1 hT hA hK a φ rot hR hProj hCartan hNeg f hf hdf hn eB
      eA heA χ hχ hχd κ hκd
  letI := hT2L
  letI := hT2R
  letI := hFinM
  obtain ⟨b, s, q, v, hCartanB, hSimple, hv, hw⟩ :=
    exists_typeB_based_weyl_of_original_normalizerComparison
      C A K CL CR F hF c e.toMulEquiv hMem hDir hBlock he a d x r hd hx hr
      θ hs hi hNeg φ rot (fun α ↦ (hR.2.2.2.2.2 α).1)
      (fun α ↦ (hR.2.2.2.2.2 α).2.1) dN u hdN hu
  refine ⟨nA, nK, cA, cK, hLA, hLK, hCompact, inferInstance, a, inferInstance,
    hs, hi, φ, rot, hR, u.trans q, v, hv, hw, ?_⟩
  intro b' δ hgδ hps
  obtain ⟨κ₀, hs₀, hδ₀, hhalf₀, hEq⟩ :=
    typeBOriginal_petiteWeylConstituents_of_lemma1210
      (C := C) (θ := θ) (hs := hs) (hi := hi) («B» := B) (a := a) (φ := φ) (rot := rot)
      (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR)
      (e := e) (m := m) (ER := ContinuousMulEquiv.refl (spinGroup Qr))
      (hxER := hProjR) hn dN u hdN hker hu hTable b s hCartanB q hSimple δ hps hgδ
  refine ⟨⟨κ₀, hs₀, hδ₀, hhalf₀⟩, ?_⟩
  intro κ hsκ hδ hhalf
  obtain ⟨_, _, hUnique⟩ := existsUnique_petite_inducing_extension_for_family
    G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hps
  have hκ : κ₀ = κ := (hUnique κ₀ ⟨hs₀, hδ₀, hhalf₀⟩).trans
    (hUnique κ ⟨hsκ, hδ, hhalf⟩).symm
  subst κ₀
  exact hEq.trans (petiteIrreducibleWeylTypes_base_eq Ac Kc (IsKilling.rootSystem a) b b' (u.trans q))

end Langlands.RealCoveringGroups
