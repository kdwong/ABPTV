import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinNormalizerMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteCoreConverse
noncomputable section
open Matrix Module Set Representation RealCoveringGroup LieAlgebra LieModule
open LieAlgebra.Orthogonal Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators
namespace Langlands.RealCoveringGroups
set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25
attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup originalOddSubmoduleGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley
attribute [local instance] originalGenuineConverseRealModule originalGenuineConverseScalarTower
  originalGenuineConverseTensorGroup originalEvenExteriorFinite
open DoubleCoverDifference
section ExteriorSpinOccurrences
variable {n : ℕ} {G E L R F V W : Type*} [Group G] [Group E] [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [ConnectedSpace R] [T2Space R] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [AddCommGroup
  V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Nm" => orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ T)
local instance originalConverseOccurrencePositiveOrder : LinearOrder T :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))
variable [TopologicalSpace (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ)))))] [IsModuleTopology ℝ (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun
  _ : (Fin (n + 1)) ↦ (-1 : ℝ)))))] (C : AlgebraicDoubleCover G E) (A K : Subgroup G) (CL :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ ((Fin (n + 1)))) ℝ) L) (CR :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R) (hpR : IsCoveringMap
  (CR.proj : R → _))
local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
variable (e : L × R ≃* ((C.preimage K))) (d : ((((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage
  A) : Set E) : Subgroup E))) ≃* ((((orthogonalProductSplitNormalizer (Function.Embedding.inr : (Fin
  (n + 1)) ↪ (Unit ⊕ (Fin (n + 1)))))).comap (CL.proj.prodMap CR.proj)))) (hd : ∀ g : ((((C.preimage
  K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup E))), (d g).val = e.symm ⟨g.val,
  g.property.1⟩) (hker : (((typeBSpinProductWeylAction CL CR))).ker.comap d.toMonoidHom =
  ((((C.preimage A)).subgroupOf (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) :
  Subgroup E))))) (u : ((((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup
  E))) ⧸ ((((C.preimage A)).subgroupOf (((C.preimage K) ⊓ Subgroup.normalizer ((C.preimage A) : Set
  E) : Subgroup E)))) ≃* SignedPermutation ((Fin (n + 1)))) (hu : ∀ g : ((((C.preimage K) ⊓
  Subgroup.normalizer ((C.preimage A) : Set E) : Subgroup E))), u (QuotientGroup.mk g) =
  ((typeBSpinProductWeylAction CL CR)) (d g)) (ER : R ≃ₜ* spinGroup
  ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))) (hzER : (ER CR.z :
  CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))) = -1)
  (hxER : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv' (spinVectorAction
  ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) (ER g) : Module.End ℝ
  (((Fin (n + 1))) → ℝ))) (δ : Representation ℂ ↥((C.preimage A) ⊓ (C.preimage K)) F) (μR :
  Representation ℂ R F) [IsIrreducible μR] (hgR : CR.IsGenuine μR) (hhalfR :
  HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2)) (μ₀ : Representation ℂ ((C.preimage K)) F) (hμ₀
  : μ₀ = typeBOriginalRightCompactPullback e μR) (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right :
  ((C.preimage A)) ⊓ ((C.preimage K)) ≤ ((C.preimage K)))) = δ)
include hd hker hu hzER hxER hgR hhalfR hμ₀ hδ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- Every native positive exterior or Hodge row with an actual right spin
row contains every original inducing type with the given canonical extension.
Both even inducing signs and the left middle boundary are included. -/
theorem typeBOriginalExteriorSpin_occurs (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ)
    (hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) :
    ∃ f : CompactMultiplicity (V := V ⊗[ℂ] W) At Kt δ ((Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom),
      f ≠ 0 := by
  letI := typeACoveredCompactChartedSpace CR hpR; letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hsR, hbR⟩ := hhalfR
  have target {X : Type} [AddCommGroup X] [Module ℂ X]
      (spinRep : Representation ℂ R X) (spinEquiv : Representation.Equiv μR spinRep) :
      Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e spinRep) :=
    Representation.Equiv.mk spinEquiv.toLinearEquiv fun k ↦ by
      rw [hμ₀]; exact spinEquiv.toIntertwiningMap.isIntertwining' (e.symm k).2
  obtain ⟨k, hk, hleft⟩ := hρ; rcases Nat.even_or_odd (n + 1) with he | ho
  · have he' : Even (Fintype.card J) := by simpa using he
    obtain ⟨ε, hε, ⟨B⟩⟩ := hσ.2 he'
    obtain ⟨γ, hγ, ⟨TR⟩⟩ := typeBRightCompact_genuine_half_level_equiv_halfSpin
      CR hpR ER hzER hxER he' μR hgR hsR hbR
    let T₀ := target _ TR; rcases hleft with ⟨hsmall, ⟨Aρ⟩⟩ | ⟨hmiddle, a, ha, ⟨Aρ⟩⟩
    · have hk' : 2 * k ≤ Fintype.card J := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsmall ⊢; omega
      have hp := typeBSignParityAlternatives k hk ε γ hε hγ
      have hf := typeBOriginalEvenExterior_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER he' δ μ₀ hδ γ T₀ ε hε k hk hk' hp
      exact typeBOriginalOccurrence_of_compact_equiv
        (typeBOriginalExternalTensorEquiv e Aρ B) (Subgroup.inclusion inf_le_right) δ hf
    · obtain ⟨r, hr⟩ := he
      simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle; omega
  · have ho' : Odd (Fintype.card J) := by simpa using ho
    obtain ⟨B⟩ := hσ.1 ho'
    obtain ⟨TR⟩ := typeBRightCompact_genuine_half_level_equiv_spin
      CR hpR ER hzER hxER ho' μR hgR hsR hbR
    let T₀ := target _ TR; rcases hleft with ⟨hsmall, ⟨Aρ⟩⟩ | ⟨hmiddle, a, ha, ⟨Aρ⟩⟩
    · have hk' : 2 * k < Fintype.card J := by
        obtain ⟨r, hr⟩ := ho
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsmall ⊢; omega
      have hf := typeBOriginalOddExterior_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER ho' δ μ₀ hδ T₀ k hk hk'
      exact typeBOriginalOccurrence_of_compact_equiv
        (typeBOriginalExternalTensorEquiv e Aρ B) (Subgroup.inclusion inf_le_right) δ hf
    · let m := k - 1
      have hdegree : m + 1 = k := by dsimp [m]; omega
      have hn : Fintype.card J = 2 * m + 1 := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle ⊢; omega
      simp only [Fintype.card_fin] at hn
      have ha' : a * a = (-1 : ℂ)^(m + 1) := by simpa only [hdegree] using ha
      have hf := typeBOriginalOddMiddle_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER ho' δ μ₀ hδ T₀ m (by simpa using hn) a ha'
      have hleftDegree : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
        have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
        rw [hcard]; simp only [Fintype.card_fin]; omega
      let degreeEquivalence (i : {l : ℕ // 2 * l = Fintype.card (Unit ⊕ₗ J)}) :=
        Representation.Equiv ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
            (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom)
          (typeBOriginalMiddleProductCompact CL e
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho').toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)) i.val i.property a)
      have E₀ : degreeEquivalence ⟨k, hmiddle⟩ := by
        refine Representation.Equiv.mk
          (TensorProduct.congr Aρ.toLinearEquiv B.toLinearEquiv) fun g ↦ ?_
        apply TensorProduct.ext'; intro v w
        have hA := Aρ.toIntertwiningMap.isIntertwining _ _ (e.symm g).1 v
        have hB := B.toIntertwiningMap.isIntertwining _ _ (e.symm g).2 w
        change Aρ (ρ (e.symm g).1 v) ⊗ₜ[ℂ] B (σ (e.symm g).2 w) = _
        exact congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) hA hB
      have hindices : (⟨m + 1, hleftDegree⟩ : {l : ℕ // 2 * l = Fintype.card (Unit ⊕ₗ J)}) =
          ⟨k, hmiddle⟩ := Subtype.ext hdegree
      have Eρσ : degreeEquivalence ⟨m + 1, hleftDegree⟩ :=
        (congrArg degreeEquivalence hindices.symm).mp E₀
      exact typeBOriginalOccurrence_of_compact_equiv (V := V ⊗[ℂ] W)
        (V' := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J)
          (m + 1) hleftDegree a).toSubmodule ⊗[ℂ]
          ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ))
        Eρσ (Subgroup.inclusion inf_le_right) δ hf
end ExteriorSpinOccurrences
end Langlands.RealCoveringGroups
