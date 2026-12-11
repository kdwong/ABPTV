import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalLemma1210Matrix
/-! Complete unverified draft of the original Lemma 12.10.  All original groups, normalized roots, actual inducing occurrences, and full Weyl actions are
retained. See original-lemma1210-proof.md. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Matrix CliffordAlgebra Module
  Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators CategoryTheory.MonObj
namespace Langlands.RealCoveringGroups
set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LieRing.ofAssociativeRing tensorAddCommGroup directSumTensorAddCommGroup
  originalEvenExteriorFinite
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
attribute [local instance 50] originalOddSubmoduleGroup
open scoped SpecialOrthogonalCayley
attribute [local instance] originalLemma1210RealModule originalLemma1210ScalarTower
  originalLemma1210RealEndAlgebra originalLemma1210TensorGroup
section OriginalAlgebraicLemma1210
attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure isKilling_typeB
local notation "ℝₐ" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E[" Y "]" => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "I[" Y "]" => 𝓘(ℝ, E[Y])
local notation "Lie[" Y "]" => GroupLieAlgebra I[Y] (Sℝ ⟶ Grp.X Y)
variable (G : Grp (Over (Spec (CommRingCat.of ℝ)))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] [IsKilling ℝ Lie[G]] [LieAlgebra.IsSimple ℝ Lie[G]]
local instance originalLemma1210AlgebraicFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ E[G])
local instance originalLemma1210AlgebraicTopologicalGroup :
    IsTopologicalGroup (Sℝ ⟶ G.X) := topologicalGroup_of_lieGroup I[G] ∞
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
  [T2Space E] (C : AlgebraicDoubleCover ((specOver ℝ ℝ) ⟶ G.X) E) (hp : IsCoveringMap (C.proj : E →
  ((specOver ℝ ℝ) ⟶ G.X))) (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut ((specOver ℝ ℝ) ⟶ G.X)) (hθ :
  ∀ y, θ y = y ≫ ϑ.hom.hom) (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
  {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) (hs : ContMDiff I[G] I[G] ∞
  θ) (hi : ContMDiff I[G] I[G] ∞ θ.symm) (B : Subgroup ((specOver ℝ ℝ) ⟶ G.X)) {nA nK : ℕ}
  [ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞
  (borelThetaIntersection θ B)] [ChartedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage (cartanFixedSubgroup θ))] [CompactSpace (C.preimage
  (cartanFixedSubgroup θ))]
local notation "IK" => 𝓘(ℝ, Fin nK → ℝ)
local notation "IA" => 𝓘(ℝ, Fin nA → ℝ)
local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
include hp hϑ hθ hc in
set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxRecDepth 4096 in
/-- The complete original Lemma 12.10 in rank at least two, with all geometric comparisons
constructed from the original algebraic group. The conclusions include exhaustion and converse
on the original normalized roots and all odd and even Table 6 multiplicities for one common full
signed Weyl identification. The rank-one companion is
`exists_typeBRankOneOriginalTable_of_algebraic_group`. -/
theorem original_typeB_lemma1210 (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec ℝₐ)))) (hA : A₀ = subgroupSchemePoints G P Sℝ)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) K₀] [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ K₀]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (K₀).subtype)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G]) (rot : a.root → ℝ → K̃)
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA) C B K₀ M₀ θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (K̃).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (f : a.root → RealSL 2 →* (Sℝ ⟶ G.X)) (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f α) 1 v = φ α (sl2TangentLieEquiv v))
    {n : ℕ} (hn : 1 ≤ n) (eB : typeB (Fin (n + 1)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])
    {L R : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [ConnectedSpace L] [T2Space L]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hRight : IsCoveringMap (CR.proj : R → _))
    [TopologicalSpace (CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
    [IsModuleTopology ℝ (CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
    (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ))) :
    let T₀ := (P : Grp (Over (Spec ℝₐ))); let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec ℝₐ) := ⟨Over.w P.arrow.hom.hom⟩
    ∀ (eA : Lie[T₀] ≃ₗ[ℝ] a)
      (heA : let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
        ∀ X, (eA X : Lie[G]) = LieGroups.homLieDifferential (I := I[T₀]) («J» := I[G]) t X)
      (χ : a.root → CharacterGroup ℝₐ T₀)
      (hχ : ∀ α, IsAlgebraicAdjointWeight G.X.left T₀.X.left P.arrow.hom.hom.left (χ α) (φ α sl2E))
      (hχd : ∀ α X, characterTangentFunctional T₀ (χ α) X = α.1 (eA X))
      (κ : a.root → CocharacterGroup ℝₐ T₀)
      (hκd : ∀ α, eA (mfderiv 𝓘(ℝ, ℝ) I[T₀] (cocharacterRealMap (κ α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1),
      OriginalTypeBLemma1210Conclusion (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B)
        (a := a) (φ := φ) (rot := rot) (hR := hR) (CL := CL) (hpL := hL)
        (CR := CR) (hpR := hRight) (ER := ER) := by
  classical
  intro T₀ _ _ _ _ eA heA χ hχ hχd κ hκd
  letI : ConnectedSpace (Sℝ ⟶ G.X) := C.surjective.connectedSpace hp.continuous
  letI : Smooth (G.X.left ↘ Spec ℝₐ) := inferInstanceAs (Smooth G.X.hom)
  letI : GeometricallyConnected (G.X.left ↘ Spec ℝₐ) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  letI : ConnectedSpace K̃ :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  obtain ⟨F, hF, d₀, x, u₀, c, e, α₀, d, u, m, w, v,
    hd₀, hθd, hx, hu₀, hcc, hcs, hblock, hmem, hdir, he, hshort, hdiag,
    hperiod, hd, hker, hu, hm, hms, hmz, hqR, hv, hw, hhalf, hfinM, hfinD, hfinN⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerApplication
      (G := G) (C := C) (hp := hp) (ϑ := ϑ) (hϑ := hϑ) (θ := θ) (hθ := hθ)
      (hc := hc) (hs := hs) (hi := hi) (B := B)
      P hP hT hA hK a φ rot hR hproj hCartan ha f hf hdf hn eB CL CR hL hRight
      eA heA χ hχ hχd κ hκd
  have Htable := typeBOriginal_lemma1210_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hL) (CR := CR) (hpR := hRight) (e := e) (m := m) (hm := hm)
    (hmz := hmz) (α₀ := α₀) (hms := hms) (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he hmem hdir d u hd hu
  exact ⟨F, hF, d₀, x, u₀, c, e, α₀, d, u, m, w, v,
    hd₀, hθd, hx, hu₀, hcc, hcs, hblock, hmem, hdir, he, hshort, hdiag,
    hperiod, hd, hker, hu, hm, hms, hmz, hqR, hv, hw, hhalf, hfinM, hfinD, hfinN, Htable⟩
end OriginalAlgebraicLemma1210
end Langlands.RealCoveringGroups
