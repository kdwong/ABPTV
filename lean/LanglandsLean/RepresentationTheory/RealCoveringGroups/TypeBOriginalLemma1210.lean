import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalLemma1210Algebraic

/-! Complete unverified draft of the original Lemma 12.10.

All original groups, normalized roots, actual inducing occurrences, and
full Weyl actions are retained. See original-lemma1210-proof.md.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Matrix CliffordAlgebra Module
  Representation RealCoveringGroup LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

open DoubleCoverDifference

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] LieRing.ofAssociativeRing
  tensorAddCommGroup directSumTensorAddCommGroup
  originalEvenExteriorFinite
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
attribute [local instance 50] originalOddSubmoduleGroup
open scoped SpecialOrthogonalCayley

attribute [local instance] originalLemma1210RealModule originalLemma1210ScalarTower
  originalLemma1210RealEndAlgebra originalLemma1210TensorGroup

local notation "SpinSpace[" index "]" => ExteriorAlgebra ℂ (Fin (Fintype.card index / 2) → ℂ)
local notation "HalfSpace[" index "," parity "," scalar "]" =>
  ↥(((typeBRightEvenCliffordExteriorEquiv («J» := index) parity)
    (normalizedCoordinateCliffordVolume
      (QuadraticMap.weightedSumSquares ℂ (fun _ : index ↦ ((-1 : ℝ) : ℂ)))
      (Pi.basisFun ℂ index))).eigenspace scalar)

private theorem originalLemma1210NegativeComplex_ortho {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    (QuadraticMap.weightedSumSquares ℂ (fun _ : Fin (n + 1) ↦ ((-1 : ℝ) : ℂ))).IsOrtho
      (Pi.basisFun ℂ (Fin (n + 1)) i) (Pi.basisFun ℂ (Fin (n + 1)) j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

section ActualSpinLemma1210

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure

local notation "ℝₐ" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E[" Y "]" => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "I[" Y "]" => 𝓘(ℝ, E[Y])
local notation "Lie[" Y "]" => GroupLieAlgebra I[Y] (Sℝ ⟶ Grp.X Y)

variable (G : Grp (Over (Spec ℝₐ)))

variable [IsAffine G.X.left]

variable [Smooth G.X.hom]

variable [GeometricallyConnected G.X.hom]

variable [IsKilling ℝ Lie[G]]

variable [LieAlgebra.IsSimple ℝ Lie[G]]

local instance actualSpinLemma1210Finite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ E[G])
local instance actualSpinLemma1210TopologicalGroup :
    IsTopologicalGroup (Sℝ ⟶ G.X) := topologicalGroup_of_lieGroup I[G] ∞

variable {E : Type}

variable [Group E]

variable [TopologicalSpace E]

variable [IsTopologicalGroup E]

variable [ConnectedSpace E]

variable [T2Space E]

variable (C : AlgebraicDoubleCover (Sℝ ⟶ G.X) E)

variable (hp : IsCoveringMap (C.proj : E → (Sℝ ⟶ G.X)))

variable (ϑ : G ⟶ G)

variable (hϑ : ϑ ≫ ϑ = 𝟙 G)

variable (θ : MulAut (Sℝ ⟶ G.X))

variable (hθ : ∀ y, θ y = y ≫ ϑ.hom.hom)

variable (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})

variable (hs : ContMDiff I[G] I[G] ∞ θ)

variable (hi : ContMDiff I[G] I[G] ∞ θ.symm)

variable (B : Subgroup (Sℝ ⟶ G.X))

variable {nA nK : ℕ}

variable [ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ B)]

variable [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ (borelThetaIntersection θ B)]

variable [ChartedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))]

variable [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage (cartanFixedSubgroup θ))]

variable [CompactSpace (C.preimage (cartanFixedSubgroup θ))]

local notation "IK" => 𝓘(ℝ, Fin nK → ℝ)
local notation "IA" => 𝓘(ℝ, Fin nA → ℝ)
local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ


variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Q₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : T ↦ (1 : ℝ))
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "L" => spinGroup Q₊
local notation "R" => spinGroup Q₋

variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Unit ⊕ Fin (n + 1) ↦ (1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Unit ⊕ Fin (n + 1) ↦ (1 : ℝ))))]

variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

local instance actualSpinLemma1210LeftFinite : FiniteDimensional ℝ (CliffordAlgebra Q₊) :=
  finiteDimensional_cliffordAlgebra Q₊
local instance actualSpinLemma1210RightFinite : FiniteDimensional ℝ (CliffordAlgebra Q₋) :=
  finiteDimensional_cliffordAlgebra Q₋
local instance actualSpinLemma1210LeftTopologicalGroup : IsTopologicalGroup L :=
  isTopologicalGroup_spinGroup Q₊
local instance actualSpinLemma1210RightTopologicalGroup : IsTopologicalGroup R :=
  isTopologicalGroup_spinGroup Q₋

include hp hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 260000 in
set_option maxRecDepth 4096 in
/-- Lemma 12.10 with the actual two Clifford Spin groups and their actual
vector projections. The definite covering groups, compact product, Cartan,
normalizer, root-reflection comparison, complete genuine petite
classification, converse, and full Table 6 multiplicities are constructed
from the original hypotheses. No compact comparison or spin equivalence is
assumed. The rank-one companion is proved in
`exists_typeBRankOneOriginalTable_of_algebraic_group`.

Blueprint: unitary_shimura.type_b_genuine_petite_table
-/
theorem exists_original_typeB_lemma1210
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec ℝₐ))))
    (hA : A₀ = subgroupSchemePoints G P Sℝ)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) K₀]
    [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ K₀]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (K₀).subtype)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
    (rot : a.root → ℝ → K̃)
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA)
      C B K₀ M₀ θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (K̃).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (f : a.root → RealSL 2 →* (Sℝ ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f α) 1 v = φ α (sl2TangentLieEquiv v))
    (hn : 1 ≤ n) (eB : typeB (Fin (n + 1)) ℝ ≃ₗ⁅ℝ⁆ Lie[G]) :
    let T₀ := (P : Grp (Over (Spec ℝₐ)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec ℝₐ) := ⟨Over.w P.arrow.hom.hom⟩
    ∀ (eA : Lie[T₀] ≃ₗ[ℝ] a)
      (heA : let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
        ∀ X, (eA X : Lie[G]) = LieGroups.homLieDifferential (I := I[T₀]) («J» := I[G]) t X)
      (χ : a.root → CharacterGroup ℝₐ T₀)
      (hχ : ∀ α, IsAlgebraicAdjointWeight G.X.left T₀.X.left P.arrow.hom.hom.left
        (χ α) (φ α sl2E))
      (hχd : ∀ α X, characterTangentFunctional T₀ (χ α) X = α.1 (eA X))
      (κ : a.root → CocharacterGroup ℝₐ T₀)
      (hκd : ∀ α, eA (mfderiv 𝓘(ℝ, ℝ) I[T₀] (cocharacterRealMap (κ α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1),

      letI : PathConnectedSpace L := pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl)
        (by simp <;> omega)
      letI : PathConnectedSpace R := pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl)
        (by simp <;> omega)
      ∃ (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
        (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
        (hL : IsCoveringMap (CL.proj : L → _)) (hRight : IsCoveringMap (CR.proj : R → _))
        (hTL : T2Space L) (hTR : T2Space R),
        letI := hTL
        letI := hTR
        (CL.z : CliffordAlgebra Q₊) = -1 ∧
        (∀ g, (CL.proj g).val = LinearMap.toMatrixAlgEquiv'
          (spinVectorAction Q₊ g : Module.End ℝ (T → ℝ))) ∧
        (CR.z : CliffordAlgebra Q₋) = -1 ∧
        (∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
          (spinVectorAction Q₋ g : Module.End ℝ (J → ℝ))) ∧
      let Mat := Matrix (T ⊕ J) (T ⊕ J) ℝ
      let emb : J ↪ T := Function.Embedding.inr
      let Nm := orthogonalProductSplitNormalizer emb
      let Np := Nm.comap (CL.proj.prodMap CR.proj)
      let wp := typeBSpinProductWeylAction CL CR
      let Ds := (diagonalSignsToSpecialOrthogonal («ι» := J)).range
      let Pc := fiberProduct
        (doubleCoverPullback CL (specialOrthogonalFixExtraLine.comp Ds.subtype))
        (preimageCover CR Ds)
      ∃ (F : (Sℝ ⟶ G.X) →* Matˣ) (hF : ContMDiff I[G] 𝓘(ℝ, Mat) ∞ F)
        (d₀ : Lie[G] ≃ₗ⁅ℝ⁆ so' T J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
        (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
        (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
        (e : L × R ≃ₜ* K̃) (α₀ : a.root)
        (d : Ñ ≃* Np) (u : Ñ ⧸ D̃ ≃* SignedPermutation J) (m : M̃ ≃* Pc)
        (w : SignedPermutation J ≃* (IsKilling.rootSystem a).weylGroup) (v : a.root → Ñ),
        (∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat)) ∧
        (∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) ∧
        (∀ X : a, (d₀ (X : Lie[G]) : Mat) =
          Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x X))
            (orthogonalProductSplitDiagonal emb (x X))ᵀ 0) ∧
        (∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X)))) ∧
        IsCoveringMap (c : K₀ → _) ∧ Function.Surjective c ∧
        (∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k)) ∧
        (∀ g, g ∈ A₀ ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices emb) ∧
        (∀ t : J → ℝ, ∃ g : A₀,
          (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t) ∧
        (∀ k, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
        e (CL.z, 1) = rot α₀ Real.pi ∧ e (CL.z, CR.z) = (preimageCover C K₀).z ∧
        (∀ α : a.root,
          let form := (IsKilling.rootSystem a).posRootForm ℤ
          let Long := ∀ β, form.rootLength β ≤ form.rootLength α
          (Long → (rot α (2 * Real.pi) : E) = C.z) ∧
            (¬ Long → (rot α (2 * Real.pi) : E) = 1)) ∧
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        (wp.ker).comap d.toMonoidHom = D̃ ∧
        (∀ g : Ñ, u (QuotientGroup.mk g) = wp (d g)) ∧
        (∀ h : M̃, ((m h).val.1.val.2, (m h).val.2.val) =
          e.symm ⟨h.val, h.property.2⟩) ∧
        m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR ∧
        m (preimageCover C M₀).z = typeBSpinCartanDiagonal CL CR ∧
        (∃ q : M̃ →* CR.preimage Ds, Function.Surjective q ∧
          (∀ h, (q h : R) = (m h).val.2.val) ∧
          (∀ h, q h = 1 ↔ h = 1 ∨ h = prescribedRootElements hR α₀) ∧
          q (preimageCover C M₀).z = (preimageCover CR Ds).z) ∧
        (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
        (∀ α, (u.trans w) (QuotientGroup.mk (v α)) =
          RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α) ∧
        (∀ α, ((v α) ^ 2).val = (prescribedRootElements hR α : E)) ∧
        Finite M̃ ∧ Finite D̃ ∧ Finite Ñ
        ∧
    (
    (
    letI := typeACoveredCompactChartedSpace CR hRight
    letI := typeACoveredCompactLieGroup CR hRight
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hRight)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (σ : Representation ℂ (CR.preimage Ds) δ)
          (hiσ : Representation.IsIrreducible σ) (hgσ : (preimageCover CR Ds).IsGenuine σ)
          (μR : Representation ℂ R δ)
          (hsR : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))) inferInstance μR),
          σ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          μR.comp (CR.preimage Ds).subtype = σ ∧ CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight CR hRight Ξ
            (label (Quotient.mk _ ⟨FDRep.of σ, hiσ, hgσ⟩)) 0 μR ∧
          (∀ ho : Odd (Fintype.card J), Nonempty (Representation.Equiv μR
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom («J» := J) (MulEquiv.refl R))))) ∧
          (∀ he : Even (Fintype.card J), ∃ ε : ℂ, ε * ε = 1 ∧
            Nonempty (Representation.Equiv μR
              ((evenCliffordVolumeAction (QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ ((-1 : ℝ) : ℂ))) (Pi.basisFun ℂ J) originalLemma1210NegativeComplex_ortho
                (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
                (typeBRightComplexCliffordHom («J» := J) (MulEquiv.refl R))))) ∧
          let «μ» := μR.comp ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom)
          ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
            «μ».comp (coveredCartanInclusion hR) = δ.ρ ∧
            (preimageCover C K₀).IsGenuine «μ» ∧ Representation.IsIrreducible «μ» ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
              (compactRootVectors hR) (1 / 2) ∧
            ∀ (ν : Representation ℂ K̃ δ)
              (hsν : IsSmoothFiniteRepresentation (I := IK) inferInstance ν),
              ν.comp (coveredCartanInclusion hR) = δ.ρ →
              HasRepresentationLevelAtMost (I := IK) inferInstance ν hsν
                (compactRootVectors hR) (1 / 2) → ν = «μ»
    )
    ∧
    (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
    (hgδ : (preimageCover C M₀).IsGenuine δ.ρ)
    (τ : FDRep ℂ K̃) [Representation.IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (hgτ : (preimageCover C K₀).IsGenuine τ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (compactRootVectors hR) 2)
    (f : IntertwiningMap (τ.ρ.comp (coveredCartanInclusion hR)) δ.ρ) (hf : f ≠ 0),
    let CL' := typeBPositiveCoordinateCover CL
    let hL' := typeBPositiveCoordinateCover_isCoveringMap CL hL
    letI := typeACoveredCompactChartedSpace CL' hL'
    letI := typeACoveredCompactLieGroup CL' hL'
    letI := typeACoveredCompactChartedSpace CR hRight
    letI := typeACoveredCompactLieGroup CR hRight
    ∃ (δR : Representation ℂ (CR.preimage Ds) δ),
      Representation.IsIrreducible δR ∧ (preimageCover CR Ds).IsGenuine δR ∧
      δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
      ∃ (μ₀ : Representation ℂ R δ),
        μ₀.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μ₀ ∧ Representation.IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel CR hRight μ₀ (1 / 2) ∧
        HasTypeBOriginalRightSpinRow (n := n) (MulEquiv.refl R) μ₀ ∧
        ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), Representation.IsIrreducible ρ.ρ ∧ Representation.IsIrreducible σ.ρ ∧
          ∃ (hρ : IsSmoothFiniteRepresentation
              (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule
                (LieAlgebra.Orthogonal.so (Fin (n + 2)) ℝ)))) inferInstance ρ.ρ)
            (hσ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))) inferInstance σ.ρ),
            let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
              (σ.ρ.comp (MonoidHom.snd L R))
            Nonempty (Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom)) ∧
            ρ.ρ CL.z = 1 ∧ CR.IsGenuine σ.ρ ∧
            ((ρ.ρ = 1 ∧
              Nonempty (Representation.Equiv ρ.ρ (Representation.trivial ℂ L ℂ)) ∧
              ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
                HasTypeBRightCompactTwoRowRestriction CR μ₀ k σ.ρ) ∨
             (ρ.ρ ≠ 1 ∧ HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ ∧
               HasTypeBOriginalRightSpinRow (n := n) (MulEquiv.refl R) σ.ρ)) ∧
            (ρ.ρ = 1 → Nonempty (Representation.Equiv (τ.ρ.comp e.toMulEquiv.toMonoidHom)
              (σ.ρ.comp (MonoidHom.snd L R))))
    )
    ∧
    (
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
      (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
      ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
        (hiδR : Representation.IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
        δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
        ∃ μR : Representation ℂ R δ,
          μR.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2), ∃ ν : FDRep ℂ R,
            IsTypeBRightCompactPetite CR hRight ν.ρ ∧
            HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (hν : IsTypeBRightCompactPetite CR hRight ν.ρ)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            let «μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ
            Representation.IsIrreducible «μ» ∧ (preimageCover C K₀).IsGenuine «μ» ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
                HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap («μ».comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0) ∧
          (∀ (ρ : FDRep ℂ L) (σ : FDRep ℂ R)
            (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ)
            (hσ : HasTypeBOriginalRightSpinRow (n := n) (MulEquiv.refl R) σ.ρ),
            let «μ» := (Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
            Representation.IsIrreducible «μ» ∧ (preimageCover C K₀).IsGenuine «μ» ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance «μ»,
                HasRepresentationLevelAtMost (I := IK) inferInstance «μ» hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap («μ».comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0)
    )
    ∧
    (
    ∀ ho : Odd (Fintype.card J),
    let spin := (typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom («J» := J) (MulEquiv.refl R))
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
          (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
          (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
          μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
          CR.IsGenuine μR ∧ HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
          (preimageCover C K₀).IsGenuine μ₀ ∧
          HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
            (compactRootVectors hR) (1 / 2) ∧
          Nonempty (Representation.Equiv μ₀
            (typeBOriginalRightCompactPullback e.toMulEquiv spin)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀) («μ» := μ₀) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] SpinSpace[J]))
              («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin 0) hres)
            (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
          (∀ (k : ℕ) (hk : 0 < k) (hk' : 2 * k < Fintype.card J),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] SpinSpace[J]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k) hres)
              (((signedSubsetRepresentation («ι» := J) k).prod
                (signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k))).comp
                  u.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity (F := δ) (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] SpinSpace[J])) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv spin k), f ≠ 0) ∧
          (∀ (m : ℕ) (hmiddle : Fintype.card J = 2 * m + 1) (a : ℂ)
            (ha : a * a = (-1 : ℂ)^(m + 1)),
            let hk : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
              have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
              omega
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] SpinSpace[J])
                («μ» := typeBOriginalMiddleProductCompact («J» := J) (V := SpinSpace[J])
                CL e.toMulEquiv spin (m + 1) hk a) hres)
              ((signedSubsetRepresentation («ι» := J) (m + 1)).comp u.toMonoidHom)) ∧
            ∃ f : CompactMultiplicity (F := δ)
              (V := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J) (m + 1) hk a).toSubmodule ⊗[ℂ] SpinSpace[J])
              (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalMiddleProductCompact CL e.toMulEquiv spin (m + 1) hk a), f ≠ 0) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            Nonempty (Representation.Equiv
              (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                («μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
              ((typeATwoRowFDRep n k).ρ.comp
                (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
            ∃ f : CompactMultiplicity (F := δ) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0)
    )
    ∧
    (
    ∀ heven : Even (n + 1),
    let heSpin : Even (Fintype.card J) := by
        change Even (Fintype.card (Fin (n + 1)))
        simpa only [Fintype.card_fin] using heven
    ∃ (Ξ : TypeBRightCompactRowCoordinates CR hRight)
      (label : GenuineFiniteCartanClasses (preimageCover CR Ds) ≃ TypeASpinLabel n),
      (∀ b₀ : TypeASpinLabel n, ∃ (σ : FDRep ℂ (CR.preimage Ds))
        (hiσ : Representation.IsIrreducible σ.ρ) (hgσ : (preimageCover CR Ds).IsGenuine σ.ρ),
        label (Quotient.mk _ ⟨σ, hiσ, hgσ⟩) = b₀ ∧
        IsPseudosphericalMType hR
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom)) ∧
        (preimageCover C M₀).IsGenuine
          (σ.ρ.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom))) ∧
      ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
        (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
        ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
          (hiδR : Representation.IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
          δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
          let b₀ := label (Quotient.mk _ ⟨FDRep.of δR, hiδR, hgδR⟩)
          let «γ» := typeBSpinLabelSign b₀
          ∃ (μR : Representation ℂ R δ) (μ₀ : Representation ℂ K̃ δ)
            (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
            (hres : μ₀.comp (coveredCartanInclusion hR) = δ.ρ),
            μ₀ = typeBOriginalRightCompactPullback e.toMulEquiv μR ∧
            μR.comp (CR.preimage Ds).subtype = δR ∧
            CR.IsGenuine μR ∧ Representation.IsIrreducible μR ∧
            HasTypeBRightCompactPlaneLevel CR hRight μR (1 / 2) ∧
            HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₀ 0 μR ∧
            (preimageCover C K₀).IsGenuine μ₀ ∧
            HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hs₀
              (compactRootVectors hR) (1 / 2) ∧
            Nonempty (Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv
              (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ»))) ∧
            HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₀ 0
              (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ») ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀) («μ» := μ₀) hres)
              (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,«γ»]))
              («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ») 0) hres)
              (Representation.trivial ℂ (Ñ ⧸ D̃) ℂ)) ∧
            Subsingleton (CompactMultiplicity (F := δ)
              (V := ((⋀[ℂ]^0 (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,-«γ»])) (C.preimage A₀) K̃ δ.ρ
              (typeBOriginalExteriorProductCompact CL e.toMulEquiv
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (-«γ»)) 0)) ∧
            (∀ (k : ℕ) (hk₀ : 0 < k) (hk : 2 * k ≤ Fintype.card J),
              let b₁ := typeBSpinLabelParityShift heven b₀ k
              let b₂ := typeBSpinLabelParityShift heven b₀ (k + 1)
              let S₁ := typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (typeBSpinLabelSign b₁)
              let S₂ := typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (typeBSpinLabelSign b₂)
              HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₁ 0 S₁ ∧
              HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₂ 0 S₂ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₁]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k) hres)
                ((signedSubsetRepresentation («ι» := J) k).comp u.toMonoidHom)) ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₂]))
                («μ» := typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k) hres)
                ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp
                  u.toMonoidHom)) ∧
              (∃ f : CompactMultiplicity (F := δ)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₁]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₁ k), f ≠ 0) ∧
              ∃ f : CompactMultiplicity (F := δ)
                (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HalfSpace[J,heSpin,typeBSpinLabelSign b₂]))
                (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalExteriorProductCompact CL e.toMulEquiv S₂ k), f ≠ 0) ∧
            (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
              (hν : IsTypeBRightCompactPetite CR hRight ν.ρ)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin «γ») k ν.ρ),
              HasTypeBRightCompactRowHighestWeight CR hRight Ξ b₀ k ν.ρ ∧
              Nonempty (Representation.Equiv (compactMultiplicityRepresentation (F := δ) (δ := δ.ρ) (μ₀ := μ₀)
                («μ» := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ) hres)
                ((typeATwoRowFDRep n k).ρ.comp
                  (SemidirectProduct.rightHom.comp u.toMonoidHom))) ∧
              ∃ f : CompactMultiplicity (F := δ) (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ), f ≠ 0) ∧
            (∀ (k : ℕ) (ν : FDRep ℂ R)
              (a : HasTypeBRightCompactTwoRowRestriction CR
                (typeBRightEvenCompactHalfSpin (n := n) (MulEquiv.refl R) heSpin (-«γ»)) k ν.ρ),
              Subsingleton (CompactMultiplicity (F := δ) (C.preimage A₀) K̃ δ.ρ
                (typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ)))
    )
    ) := by
  classical
  intro T₀ _ _ _ _ eA heA χ hχ hχd κ hκd
  letI : PathConnectedSpace L := pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl)
    (by simp <;> omega)
  letI : PathConnectedSpace R := pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl)
    (by simp <;> omega)
  obtain ⟨CL, hL, hzL, hxL, hcL, htL, hlpL⟩ := exists_definiteSpin_actualCover
    («J» := T) 1 (Or.inl rfl) (by simp <;> omega)
  obtain ⟨CR, hRight, hzR, hxR, hcR, htR, hlpR⟩ := exists_definiteSpin_actualCover
    («J» := J) (-1) (Or.inr rfl) (by simp <;> omega)
  letI : T2Space L := htL
  letI : T2Space R := htR
  refine ⟨CL, CR, hL, hRight, htL, htR, hzL, hxL, hzR, hxR, ?_⟩
  exact original_typeB_lemma1210
    (G := G) (C := C) (hp := hp) (ϑ := ϑ) (hϑ := hϑ) (θ := θ) (hθ := hθ)
    (hc := hc) (hs := hs) (hi := hi) (B := B)
    P hP hT hA hK a φ rot hR hproj hCartan ha f hf hdf hn eB CL CR hL hRight
    (ContinuousMulEquiv.refl R) hzR hxR eA heA χ hχ hχd κ hκd

end ActualSpinLemma1210

end Langlands.RealCoveringGroups
