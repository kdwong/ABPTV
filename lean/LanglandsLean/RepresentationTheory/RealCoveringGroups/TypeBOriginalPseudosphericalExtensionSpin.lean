import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootFamilyCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizedPseudosphericalSpin
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension

/-! The original pseudospherical inducing extension is the explicit spin target. -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

local instance extensionSpinRealModule (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T := Module.restrictScalars ℝ ℂ T
local instance extensionSpinScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T

variable {n : ℕ} {V E X H G L R Z EA HA : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] {IG : ModelWithCorners ℝ V X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L] [T2Space L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R] [CompactSpace R]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "M₀" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "𝔤" => GroupLieAlgebra IG G

local instance originalExtensionSpinRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalExtensionSpinTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ V)
local instance (priority := 2000) originalExtensionSpinMatrixTopology : TopologicalSpace M₀ :=
  let N : NormedAddCommGroup M₀ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance originalExtensionSpinMatrixComplete : CompleteSpace M₀ :=
  FiniteDimensional.complete ℝ _

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
  {IK : ModelWithCorners ℝ H H}
  [ChartedSpace H (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [PathConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  {B M : Subgroup G}
  [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

local notation "K̃" => C.preimage (cartanFixedSubgroup θ)
local notation "D" => preimageCover C (cartanFixedSubgroup θ)


local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ
  (fun _ : Fin (n + 1) ↦ ((-1 : ℝ) : ℂ))
local notation "b꜀" => Pi.basisFun ℂ (Fin (n + 1))

private theorem extensionSpinCoordinateOrtho (i j : J) (hij : i ≠ j) :
    Q꜀.IsOrtho (b꜀ i) (b꜀ j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
/-- In odd right dimension every original genuine pseudospherical compact
extension of the given inducing representation is the explicit right spin
representation. The compact equivalence and the short Cartan endpoint are
constructed from the original normalized root family. -/
theorem exists_typeBOriginal_pseudospherical_extension_equiv_spin
    (ho : Odd (Fintype.card J)) (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J ℝ)]
    (hC : IsCoveringMap (C.proj : E → G))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → K̃)
    (hF : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀))
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : cartanFixedSubgroup θ →*
      (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hc : IsCoveringMap (c : _ → _)) (hcs : Function.Surjective c)
    (hblock : ∀ k : cartanFixedSubgroup θ,
      (f₀ (k : G) : M₀) = orthogonalProductBlockMatrix (c k))
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup T ℝ))
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup J ℝ))
    (α₀ : a.root) (j₀ : J) (hα₀ : ∀ X : a, α₀.1 X = x X j₀)
    (hshort : C.proj (γ α₀ Real.pi : E) ≠ 1)
    (hper : ∀ α,
      let Q := (IsKilling.rootSystem a).posRootForm ℤ
      let Long := ∀ β, Q.rootLength β ≤ Q.rootLength α
      (Long → (γ α (2 * Real.pi) : E) = C.z) ∧
        (¬ Long → (γ α (2 * Real.pi) : E) = 1))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (δ : FDRep ℂ (C.preimage M)) (hps : IsPseudosphericalMType hF δ.ρ)
    (hgδ : (preimageCover C M).IsGenuine δ.ρ)
    (μ₀ : Representation ℂ K̃ δ)
    (hμ₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
    (hres : μ₀.comp (coveredCartanInclusion hF) = δ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hμ₀
      (compactRootVectors hF) (1 / 2)) :
    ∃ e : (L × R) ≃ₜ* K̃,
      (∀ k, c ((D).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
      coveredCartanInclusion hF (prescribedRootElements hF α₀) = e (CL.z, 1) ∧
      e (CL.z, CR.z) = (D).z ∧
      Nonempty (Representation.Equiv μ₀
        (((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
          (typeBRightComplexCliffordHom ER.toMulEquiv)).comp
            ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom))) := by
  obtain ⟨e, hproj, hm, hdiag, _⟩ :=
    exists_typeBOriginalRootFamily_product_with_cartan_short_endpoint C θ hθ hθi
      hn hC a hneg φ γ hF f₀ hf₀ D₀ hdf₀ hDθ x hx u hu c hc hcs hblock
      CL CR hpL hpR α₀ j₀ hα₀ hshort hper δ.ρ hps
  let q := coveredCartanInclusion hF
  let m := prescribedRootElements hF α₀
  have hinj : Function.Injective q := by
    intro y z hyz
    exact Subtype.ext (congrArg (fun k : K̃ ↦ (k : E)) hyz)
  letI : IsIrreducible δ.ρ := hps.1
  letI : IsIrreducible (μ₀.comp q) := by
    rw [show μ₀.comp q = δ.ρ from hres]
    infer_instance
  letI : IsIrreducible μ₀ := isIrreducible_of_restriction μ₀ q
  let τ : FDRep ℂ K̃ := FDRep.of μ₀
  letI : IsIrreducible τ.ρ := inferInstanceAs (IsIrreducible μ₀)
  have hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ := hμ₀
  let f : IntertwiningMap (τ.ρ.comp q) δ.ρ :=
    { toLinearMap := LinearMap.id
      isIntertwining' h := by
        change (μ₀.comp q) h = δ.ρ h
        exact DFunLike.congr_fun hres h }
  letI : Nontrivial (Representation.asModule δ.ρ) := IsSimpleModule.nontrivial ℂ[C.preimage M] (Representation.asModule δ.ρ)
  obtain ⟨v, hv⟩ := exists_ne (0 : (Representation.asModule δ.ρ))
  have hv' : (Representation.asModuleEquiv δ.ρ) v ≠ 0 := by
    intro h
    exact hv ((Representation.asModuleEquiv δ.ρ).injective (h.trans (map_zero (Representation.asModuleEquiv δ.ρ)).symm))
  have hf : f ≠ 0 := by
    intro hzero
    have h := congrArg (fun g : IntertwiningMap (τ.ρ.comp q) δ.ρ ↦
      g ((Representation.asModuleEquiv δ.ρ) v)) hzero
    change (Representation.asModuleEquiv δ.ρ) v = 0 at h
    exact hv' h
  have hqz : q (preimageCover C M).z = (D).z := Subtype.ext rfl
  have hg : τ.ρ (D).z = -1 := by
    apply LinearMap.ext
    intro v
    change μ₀ (D).z v = -v
    have h := congrArg (fun A : Module.End ℂ δ ↦ A v)
      (DFunLike.congr_fun hres (preimageCover C M).z)
    change μ₀ (q (preimageCover C M).z) v = δ.ρ (preimageCover C M).z v at h
    rw [hqz] at h
    exact h.trans (hgδ v)
  have hb (k : L × R) :
      (f₀ ((C.proj.comp (K̃).subtype) (e k)) : M₀) =
        orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2) := by
    calc
      _ = orthogonalProductBlockMatrix (c ((D).proj (e k))) := hblock ((D).proj (e k))
      _ = _ := congrArg orthogonalProductBlockMatrix (hproj k)
  have hspin := typeBOriginalCompact_pseudospherical_equiv_spin_of_normalized_roots ho
    hn CL hpL CR hpR ER hzER hxER e τ hτ q hinj m hm
    δ.ρ (hps.2 α₀) f hf (D).z hdiag hg
    a θ hθ hθi hneg D₀ hDθ x hx u hu f₀ hf₀ hdf₀
    (C.proj.comp (K̃).subtype) hb φ γ
    (fun α ↦ (hF.2.2.2.2.2 α).1) (fun α ↦ (hF.2.2.2.2.2 α).2.1) hlevel
  exact ⟨e, hproj, hm, hdiag, hspin⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
/-- In even right dimension every original genuine pseudospherical compact
extension of the given inducing representation is an explicit right half-spin
representation. The compact equivalence and the short Cartan endpoint are
constructed from the original normalized root family. -/
theorem exists_typeBOriginal_pseudospherical_extension_equiv_halfSpin
    (he : Even (Fintype.card J)) (hn : 1 ≤ n) [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB J ℝ)]
    (hC : IsCoveringMap (C.proj : E → G))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → K̃)
    (hF : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f₀ : G →* M₀ˣ) (hf₀ : ContMDiff IG 𝓘(ℝ, M₀) ∞ f₀)
    (D₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hdf₀ : ∀ X, matrixGroupLieDifferential f₀ hf₀ X = (D₀ X : M₀))
    (hDθ : ∀ X, (D₀ (mulAutDifferential θ hθ hθi X) : M₀) = -(D₀ X : M₀)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (D₀ (X : 𝔤) : M₀) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : cartanFixedSubgroup θ →*
      (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hc : IsCoveringMap (c : _ → _)) (hcs : Function.Surjective c)
    (hblock : ∀ k : cartanFixedSubgroup θ,
      (f₀ (k : G) : M₀) = orthogonalProductBlockMatrix (c k))
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup T ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup T ℝ))
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup J ℝ))
    (α₀ : a.root) (j₀ : J) (hα₀ : ∀ X : a, α₀.1 X = x X j₀)
    (hshort : C.proj (γ α₀ Real.pi : E) ≠ 1)
    (hper : ∀ α,
      let Q := (IsKilling.rootSystem a).posRootForm ℤ
      let Long := ∀ β, Q.rootLength β ≤ Q.rootLength α
      (Long → (γ α (2 * Real.pi) : E) = C.z) ∧
        (¬ Long → (γ α (2 * Real.pi) : E) = 1))
    (ER : R ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
    (hzER : (ER CR.z : CliffordAlgebra
      (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
    (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
        (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))
    (δ : FDRep ℂ (C.preimage M)) (hps : IsPseudosphericalMType hF δ.ρ)
    (hgδ : (preimageCover C M).IsGenuine δ.ρ)
    (μ₀ : Representation ℂ K̃ δ)
    (hμ₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
    (hres : μ₀.comp (coveredCartanInclusion hF) = δ.ρ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance μ₀ hμ₀
      (compactRootVectors hF) (1 / 2)) :
    ∃ e : (L × R) ≃ₜ* K̃,
      (∀ k, c ((D).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
      coveredCartanInclusion hF (prescribedRootElements hF α₀) = e (CL.z, 1) ∧
      e (CL.z, CR.z) = (D).z ∧
      ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv μ₀
        (((evenCliffordVolumeAction Q꜀ b꜀ extensionSpinCoordinateOrtho
          (typeBRightEvenCliffordExteriorEquiv («J» := J) he) ε).toMonoidHom.comp
            (typeBRightComplexCliffordHom ER.toMulEquiv)).comp
              ((MonoidHom.snd L R).comp e.symm.toMulEquiv.toMonoidHom))) := by
  obtain ⟨e, hproj, hm, hdiag, _⟩ :=
    exists_typeBOriginalRootFamily_product_with_cartan_short_endpoint C θ hθ hθi
      hn hC a hneg φ γ hF f₀ hf₀ D₀ hdf₀ hDθ x hx u hu c hc hcs hblock
      CL CR hpL hpR α₀ j₀ hα₀ hshort hper δ.ρ hps
  let q := coveredCartanInclusion hF
  let m := prescribedRootElements hF α₀
  have hinj : Function.Injective q := by
    intro y z hyz
    exact Subtype.ext (congrArg (fun k : K̃ ↦ (k : E)) hyz)
  letI : IsIrreducible δ.ρ := hps.1
  letI : IsIrreducible (μ₀.comp q) := by
    rw [show μ₀.comp q = δ.ρ from hres]
    infer_instance
  letI : IsIrreducible μ₀ := isIrreducible_of_restriction μ₀ q
  let τ : FDRep ℂ K̃ := FDRep.of μ₀
  letI : IsIrreducible τ.ρ := inferInstanceAs (IsIrreducible μ₀)
  have hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ := hμ₀
  let f : IntertwiningMap (τ.ρ.comp q) δ.ρ :=
    { toLinearMap := LinearMap.id
      isIntertwining' h := by
        change (μ₀.comp q) h = δ.ρ h
        exact DFunLike.congr_fun hres h }
  letI : Nontrivial (Representation.asModule δ.ρ) := IsSimpleModule.nontrivial ℂ[C.preimage M] (Representation.asModule δ.ρ)
  obtain ⟨v, hv⟩ := exists_ne (0 : (Representation.asModule δ.ρ))
  have hv' : (Representation.asModuleEquiv δ.ρ) v ≠ 0 := by
    intro h
    exact hv ((Representation.asModuleEquiv δ.ρ).injective (h.trans (map_zero (Representation.asModuleEquiv δ.ρ)).symm))
  have hf : f ≠ 0 := by
    intro hzero
    have h := congrArg (fun g : IntertwiningMap (τ.ρ.comp q) δ.ρ ↦
      g ((Representation.asModuleEquiv δ.ρ) v)) hzero
    change (Representation.asModuleEquiv δ.ρ) v = 0 at h
    exact hv' h
  have hqz : q (preimageCover C M).z = (D).z := Subtype.ext rfl
  have hg : τ.ρ (D).z = -1 := by
    apply LinearMap.ext
    intro v
    change μ₀ (D).z v = -v
    have h := congrArg (fun A : Module.End ℂ δ ↦ A v)
      (DFunLike.congr_fun hres (preimageCover C M).z)
    change μ₀ (q (preimageCover C M).z) v = δ.ρ (preimageCover C M).z v at h
    rw [hqz] at h
    exact h.trans (hgδ v)
  have hb (k : L × R) :
      (f₀ ((C.proj.comp (K̃).subtype) (e k)) : M₀) =
        orthogonalProductBlockMatrix (CL.proj k.1, CR.proj k.2) := by
    calc
      _ = orthogonalProductBlockMatrix (c ((D).proj (e k))) := hblock ((D).proj (e k))
      _ = _ := congrArg orthogonalProductBlockMatrix (hproj k)
  have hspin := typeBOriginalCompact_pseudospherical_equiv_halfSpin_of_normalized_roots he
    hn CL hpL CR hpR ER hzER hxER e τ hτ q hinj m hm
    δ.ρ (hps.2 α₀) f hf (D).z hdiag hg
    a θ hθ hθi hneg D₀ hDθ x hx u hu f₀ hf₀ hdf₀
    (C.proj.comp (K̃).subtype) hb φ γ
    (fun α ↦ (hF.2.2.2.2.2 α).1) (fun α ↦ (hF.2.2.2.2.2 α).2.1) hlevel
  exact ⟨e, hproj, hm, hdiag, hspin⟩

end Langlands.RealCoveringGroups
