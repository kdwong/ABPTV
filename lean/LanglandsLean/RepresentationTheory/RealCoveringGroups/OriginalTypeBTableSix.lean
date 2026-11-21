import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveredPetiteConstituentTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalBasedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanNormalizerApplication
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizedTableExhaustion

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

section TypeBCompactProduct

open scoped Matrix.Norms.Operator

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan

variable {n : ℕ} {L D : Type} [Group L] [Group D]

local notation "J₀" => Fin (n + 2)
local notation "U₀" => Unit ⊕ J₀
local notation "Mat₀" => Matrix (U₀ ⊕ J₀) (U₀ ⊕ J₀) ℝ
local notation "insert₀" => (Function.Embedding.inr : J₀ ↪ U₀)
local notation "O₀" => Matrix.specialOrthogonalGroup U₀ ℝ × Matrix.specialOrthogonalGroup J₀ ℝ
local notation "N₀" => orthogonalProductSplitNormalizer insert₀

private local instance (priority := 2000) : TopologicalSpace Mat₀ :=
  let matrixNorm : NormedAddCommGroup Mat₀ := inferInstance
  matrixNorm.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private local instance : CompleteSpace Mat₀ := FiniteDimensional.complete ℝ _
private local instance : ChartedSpace Mat₀ Mat₀ˣ := Units.instChartedSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The signed quotient used to compute the rows of Table 6 is the same
quotient that identifies the original quarter turns with the root reflections. -/
theorem OriginalTypeBTableSix.of_compactProduct
    [LieAlgebra.IsSimple ℝ Lie[G]]
    {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    [Finite ↥(Ac ⊓ Kc)]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot)
    (hNeg : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup U₀ ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) D)
    (F : (S ⟶ G.X) →* Mat₀ˣ) (hF : ContMDiff (J G) 𝓘(ℝ, Mat₀) ∞ F)
    (c : K →* O₀) (e : L × D ≃* Kc)
    (hA : ∀ g, g ∈ A ↔ (F g : Mat₀) ∈ orthogonalSplitCartanMatrices insert₀)
    (hDir : ∀ t : J₀ → ℝ, ∃ x : A,
      (F x.val : Mat₀).toBlocks₁₂ = orthogonalProductSplitDiagonal insert₀ t)
    (hBlock : ∀ k : K, (F k.val : Mat₀) = orthogonalProductBlockMatrix (c k))
    (he : ∀ x : L × D, c ((preimageCover C K).proj (e x)) = (CL.proj x.1, CR.proj x.2))
    (d : Lie[G] ≃ₗ⁅ℝ⁆ so' U₀ J₀ ℝ) (x : a ≃ₗ[ℝ] (J₀ → ℝ))
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J₀ ℝ)).root)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat₀))
    (hx : ∀ X : a, (d (X : Lie[G]) : Mat₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal insert₀ (x X))
        (orthogonalProductSplitDiagonal insert₀ (x X))ᵀ 0)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (dN : ↥N ≃* (N₀).comap (CL.proj.prodMap CR.proj)) (u : W ≃* SignedPermutation J₀)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) =
      orthogonalProductSplitWeylAction insert₀
        ((CL.proj.prodMap CR.proj).subgroupComap N₀ (dN g)))
    (hRows : OriginalTypeBTableSixRows G θ C B₀ hR u) :
    OriginalTypeBTableSix G θ C B₀ n := by
  letI : IsTriangularizable ℝ a Lie[G] := hR.2.2.2.2.1
  letI : IsKilling ℝ (typeB J₀ ℝ) := isKilling_typeB
  have hBased := exists_typeB_based_weyl_of_original_normalizerComparison
    C A K CL CR F hF c e hA hDir hBlock he a d x r hd hx hr θ hs hi hNeg φ rot
    (fun α ↦ (hR.2.2.2.2.2 α).1) (fun α ↦ (hR.2.2.2.2.2 α).2.1)
    dN u hdN hu
  exact ⟨nA, nK, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, a, inferInstance, hs, hi, φ, rot, hR, u, hBased, hRows⟩

variable [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] [ConnectedSpace D] [CompactSpace D]

local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ (fun _ : J₀ ↦ (-1 : ℝ))

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- A common choice of orthogonal coordinates for the normalized family gives
both assertions of Table 6 and the identification of its signed Weyl action. -/
theorem OriginalTypeBTableSix.of_normalized_compactProduct
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    [LieAlgebra.IsSimple ℝ Lie[G]]
    {nA nK : ℕ}
    [ChartedSpace (Fin nA → ℝ) A] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ A]
    [ChartedSpace (Fin nK → ℝ) Kc] [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Kc] [CompactSpace Kc]
    [Finite ↥(Ac ⊓ Kc)]
    [TopologicalSpace (CliffordAlgebra Qᵣ)] [IsModuleTopology ℝ (CliffordAlgebra Qᵣ)]
    {a : LieSubalgebra ℝ Lie[G]} [a.IsCartanSubalgebra]
    {hs : ContMDiff (J G) (J G) ∞ θ} {hi : ContMDiff (J G) (J G) ∞ θ.symm}
    {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]} {rot : a.root → ℝ → Kc}
    (hR : IsNormalizedRootFamily (IG := J G) (IK := 𝓘(ℝ, Fin nK → ℝ))
      (IA := 𝓘(ℝ, Fin nA → ℝ)) C B K M θ hs hi a φ rot)
    (hNeg : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup U₀ ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J₀ ℝ) D)
    (hpL : IsCoveringMap (CL.proj : L → _)) (hpR : IsCoveringMap (CR.proj : D → _))
    (ER : D ≃ₜ* spinGroup Qᵣ)
    (hzER : (ER CR.z : CliffordAlgebra Qᵣ) = -1)
    (hxER : ∀ y : D, (CR.proj y).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qᵣ (ER y) : Module.End ℝ (J₀ → ℝ)))
    (F : (S ⟶ G.X) →* Mat₀ˣ) (hF : ContMDiff (J G) 𝓘(ℝ, Mat₀) ∞ F)
    (c : K →* O₀) (e : L × D ≃ₜ* Kc)
    (hA : ∀ g, g ∈ A ↔ (F g : Mat₀) ∈ orthogonalSplitCartanMatrices insert₀)
    (hDir : ∀ t : J₀ → ℝ, ∃ x : A,
      (F x.val : Mat₀).toBlocks₁₂ = orthogonalProductSplitDiagonal insert₀ t)
    (hBlock : ∀ k : K, (F k.val : Mat₀) = orthogonalProductBlockMatrix (c k))
    (he : ∀ x : L × D, c ((preimageCover C K).proj (e x)) = (CL.proj x.1, CR.proj x.2))
    (α₀ : a.root)
    (hm : coveredCartanInclusion hR (prescribedRootElements hR α₀) = e (CL.z, 1))
    (hz : e (CL.z, CR.z) = (preimageCover C K).z)
    (d : Lie[G] ≃ₗ⁅ℝ⁆ so' U₀ J₀ ℝ) (x : a ≃ₗ[ℝ] (J₀ → ℝ))
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J₀ ℝ)).root)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat₀))
    (hdθ : ∀ X, (d (mulAutDifferential θ hs hi X) : Mat₀) = -(d X : Mat₀)ᵀ)
    (hx : ∀ X : a, (d (X : Lie[G]) : Mat₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal insert₀ (x X))
        (orthogonalProductSplitDiagonal insert₀ (x X))ᵀ 0)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (dN : ↥N ≃* (N₀).comap (CL.proj.prodMap CR.proj)) (u : W ≃* SignedPermutation J₀)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker : (typeBSpinProductWeylAction CL CR).ker.comap dN.toMonoidHom = (Ac).subgroupOf N)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) = typeBSpinProductWeylAction CL CR (dN g)) :
    OriginalTypeBTableSix G θ C B₀ n := by
  letI : IsKilling ℝ Lie[G] := inferInstance
  have hn : 1 ≤ n + 1 := by omega
  have hkerMatrix :
      let w₀ := (orthogonalProductSplitWeylAction insert₀).comp
        ((CL.proj.prodMap CR.proj).subgroupComap N₀)
      w₀.ker.comap dN.toMonoidHom = (Ac).subgroupOf N := by
    simpa only [typeBSpinProductWeylAction] using hker
  have huMatrix (g : ↥N) : u (QuotientGroup.mk g) =
      orthogonalProductSplitWeylAction insert₀
        ((CL.proj.prodMap CR.proj).subgroupComap N₀ (dN g)) := by
    simpa only [typeBSpinProductWeylAction, MonoidHom.comp_apply] using hu g
  have hb (y : L × D) : (F (C.proj (e y).val) : Mat₀) =
      orthogonalProductBlockMatrix (CL.proj y.1, CR.proj y.2) := by
    change (F ((preimageCover C K).proj (e y)).val : Mat₀) = _
    rw [hBlock, he]
  apply OriginalTypeBTableSix.of_compactProduct G θ C B₀ hR hNeg CL CR F hF c
    e.toMulEquiv hA hDir hBlock he d x r hd hx hr dN u hdN huMatrix
  intro δ hgδ hpδ
  obtain ⟨κ, hsκ, hδ, hκhalf⟩ :=
    (existsUnique_petite_inducing_extension_for_family G ϑ hϑ θ hθ hc C B₀ hp hG hB hR δ hpδ).exists
  obtain ⟨κᵣ, label, hiκᵣ, hgκᵣ, ⟨eκ⟩, hModel, ⟨hsκᵣ, hκᵣhalf⟩, hExhaust⟩ :=
    exists_typeB_originalTableRow_of_normalized_family C θ B hn hs hi a hNeg φ rot hR
      CL CR hpL hpR e ER hzER hxER α₀ hm hz dN u hdN hkerMatrix huMatrix d hdθ x hx r hr F hF hd hb
      δ hpδ hgδ κ hsκ hδ hκhalf
  letI := hiκᵣ
  refine ⟨δ, ⟨Representation.Equiv.refl δ.ρ⟩, κ, hsκ, hδ, hκhalf, label, hExhaust, ?_⟩
  intro row hLabel
  by_cases hExterior : row.leftHighestWeight ≠ .trivial
  · exact exists_typeB_originalPetiteForExteriorTableRow C θ B hn hs hi a hNeg φ rot hR
      CL CR hpL hpR e ER hzER hxER dN u hdN hkerMatrix huMatrix d hdθ x hx r hr F hF hd hb
      δ κ hδ κᵣ eκ label hModel row hLabel hExterior
  · have hTrivial : row.leftHighestWeight = .trivial := not_ne_iff.mp hExterior
    cases row
    case singleFactor β k =>
      exact exists_typeB_originalPetiteForSingleFactorTableRow C θ B hn hs hi a hNeg φ rot hR
        CL CR hpL hpR e ER hzER hxER dN u hdN hkerMatrix huMatrix d hdθ x hx r hr F hF hd hb
        δ κ hδ κᵣ hgκᵣ eκ β k hsκᵣ hκᵣhalf
    all_goals cases hTrivial

include hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
/-- For the original connected nonlinear type B cover, the normalized split
Cartan and its compact orthogonal factors supply Table 6. -/
theorem exists_original_typeB_tableSix
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (eB : typeB J₀ ℝ ≃ₗ⁅ℝ⁆ Lie[G]) : OriginalTypeBTableSix G θ C B₀ n := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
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
  let Qₗ := QuadraticMap.weightedSumSquares ℝ (fun _ : U₀ ↦ (1 : ℝ))
  let Qr := Qᵣ
  letI : TopologicalSpace (CliffordAlgebra Qₗ) := moduleTopology ℝ _
  letI : TopologicalSpace (CliffordAlgebra Qr) := moduleTopology ℝ _
  letI : IsModuleTopology ℝ (CliffordAlgebra Qₗ) := ⟨rfl⟩
  letI : IsModuleTopology ℝ (CliffordAlgebra Qr) := ⟨rfl⟩
  letI : IsTopologicalGroup (spinGroup Qₗ) := isTopologicalGroup_spinGroup Qₗ
  letI : IsTopologicalGroup (spinGroup Qr) := isTopologicalGroup_spinGroup Qr
  have hn : 1 ≤ n + 1 := by omega
  have hU : 1 < Fintype.card U₀ := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  have hJ : 1 < Fintype.card J₀ := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨CL, hpL, _, _, hCompactL, hT2L, _⟩ :=
    exists_definiteSpin_actualCover («J» := U₀) 1 (Or.inl rfl) hU
  obtain ⟨CR, hpR, hzR, hProjR, hCompactR, hT2R, _⟩ :=
    exists_definiteSpin_actualCover («J» := J₀) (-1) (Or.inr rfl) hJ
  letI := hCompactL
  letI := hCompactR
  letI := hT2L
  letI := hT2R
  letI : PathConnectedSpace (spinGroup Qₗ) := pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl) hU
  letI : PathConnectedSpace (spinGroup Qr) := pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl) hJ
  obtain ⟨F, hF, d, x, r, c, e, α₀, dN, u, _, _, _, hd, hdθ, hx, hr, _, _, hBlock,
      hMem, hDir, he, hShort, hScalar, _, hdN, hker, hu, _, _, _, _, _, _, _, hFin, _, _⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerApplication G C hp ϑ hϑ θ hθ hc hs hi B
      P hP.1 hT hA hK a φ rot hR hProj hCartan hNeg f hf hdf hn eB CL CR hpL hpR
      eA heA χ hχ hχd κ hκd
  letI : Finite ↥(Ac ⊓ Kc) := hFin
  have hm : coveredCartanInclusion hR (prescribedRootElements hR α₀) = e (CL.z, 1) :=
    (Subtype.ext rfl : coveredCartanInclusion hR (prescribedRootElements hR α₀) = rot α₀ Real.pi).trans
      hShort.symm
  exact OriginalTypeBTableSix.of_normalized_compactProduct G ϑ hϑ θ hθ hc C B₀ hp hG hB hR hNeg
    CL CR hpL hpR (ContinuousMulEquiv.refl (spinGroup Qr)) hzR hProjR F hF c e
    hMem hDir hBlock he α₀ hm hScalar d x r hd hdθ hx hr dN u hdN hker hu

end TypeBCompactProduct

end Langlands.RealCoveringGroups
