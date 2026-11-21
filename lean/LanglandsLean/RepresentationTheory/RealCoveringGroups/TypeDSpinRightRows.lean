import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinExteriorInducingAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinExteriorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinExteriorLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinTableFiveShape

/-! # Occurrence of the right-factor rows of Table 5 -/

noncomputable section

open CategoryTheory Langlands.ClassicalAndExceptionalGroups CliffordAlgebra LieAlgebra Matrix Module
  RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {L E : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [PathConnectedSpace L]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "M" => specialLinearDiagonalCartan J ⊓ specialLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (C : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)) (s : ℝ)

local notation "R" => C.preimage (specialLinearOrthogonalSubgroup J)
local notation "CR" => typeACompactOrthogonalCover C
local notation "hR" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "Mc" => C.preimage M
local notation "Cc" => preimageCover C M
local notation "N" => Subgroup.comap (CL.proj.prodMap (AlgebraicDoubleCover.proj CR))
  (orthogonalProductSplitNormalizer (Function.Embedding.refl J))
local notation "w" => spinProductNormalizerWeylAction CL CR
local notation "wq" => QuotientGroup.kerLift w
local notation "D" => MonoidHom.ker w
local notation "Z" => typeDSpinPairedRootVectors CL CR hL hR
local notation "πR" => MonoidHom.snd L R
local notation "πL" => CL.proj.comp (MonoidHom.fst L R)
local notation "iM" => Subgroup.inclusion (show Mc ≤ R from fun _ h ↦ h.2)
local notation "dR" => typeDSpinRightCartanProjection C CL
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "Cl" => CliffordAlgebra Q

private local instance (F : Type*) [AddCommGroup F] [Module ℂ F] : Module ℝ F :=
  Module.restrictScalars ℝ ℂ F
private local instance (F : Type*) [AddCommGroup F] [Module ℂ F] : IsScalarTower ℝ ℂ F :=
  IsScalarTower.restrictScalars ℝ ℂ F

private local instance (X Y : Type*) [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] : AddCommGroup (X ⊗[ℂ] Y) :=
  TensorProduct.addCommGroup

private local instance (k : ℕ) (hk : 2 * k = Fintype.card J) (a : ℂ) :
    AddCommGroup ↥((compactMiddleExteriorEigenspace («J» := J) k hk a).toSubmodule) :=
  Submodule.addCommGroup _

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))]
  [Finite (MonoidHom.ker
    (spinProductNormalizerWeylAction CL (typeACompactOrthogonalCover C)))]
  [PathConnectedSpace (C.preimage (specialLinearOrthogonalSubgroup (Fin (n + 1))))]

set_option maxHeartbeats 2000000 in
/-- Each Weyl row with a specified genuine right inducing type is realized
by a genuine petite representation of the compact product. The tensor
restriction is for the actual Cartan denominator. -/
theorem exists_typeDSpinRightTableFiveRows (hn : 2 ≤ n) (hs : s = 1 ∨ s = -1)
    (e : R ≃ₜ* spinGroup Q) (hz : (e (CR).z : Cl) = -1)
    (hx : ∀ g, ((CR).proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (e g) : Module.End ℝ (J → ℝ))) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    letI := typeACoveredCompactLieGroup CL hL
    letI := typeACoveredCompactLieGroup CR hR
    ∃ label : GenuineFiniteCartanClasses Cc ≃ TypeASpinLabel n,
    ∀ (δ : FDRep ℂ Mc) (hi : IsIrreducible δ.ρ) (hg : (Cc).IsGenuine δ.ρ)
      (row : TypeDSpinWeylRows n),
    let b := label (Quotient.mk _ ⟨δ, hi, hg⟩)
    ∃ (μ : FDRep ℂ (L × R)) (μ₀ : Representation ℂ (L × R) δ)
      (hm : IsSmoothFiniteRepresentation (I := (Iₒ).prod Iₒ) inferInstance μ.ρ)
      (hm₀ : IsSmoothFiniteRepresentation (I := (Iₒ).prod Iₒ) inferInstance μ₀),
    IsIrreducible μ.ρ ∧ (∀ v, μ.ρ (CL.z, (CR).z) v = -v) ∧
    ((μ₀.comp (N).subtype).comp (D).subtype) = δ.ρ.comp dR ∧
    HasRepresentationLevelAtMost (I := (Iₒ).prod Iₒ) _ μ.ρ hm Z 2 ∧
    HasRepresentationLevelAtMost (I := (Iₒ).prod Iₒ) _ μ₀ hm₀ Z (1 / 2) ∧
    TypeDSpinTableFiveRightShape CR hR CL.proj ⟨.right, b, row⟩ μ inferInstance μ₀ ∧
    Nonempty (Representation.Equiv
      (normalizerTensorRepresentation D (μ₀.comp (N).subtype) ((typeDSpinWeylFDRep row).ρ.comp wq))
      (μ.ρ.comp (N).subtype)) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  letI := typeACoveredCompactLieGroup CL hL
  letI := typeACoveredCompactLieGroup CR hR
  obtain ⟨opp, hopp, p, h, d, label, f, c, hh, hinj, hpos, hpos', hanti, hfix, hdiff, hc, hχ, H⟩ :=
    exists_typeDSpinRightSingleFactorRows C hp CL.proj hn CL.surjective
  refine ⟨label, ?_⟩
  intro δ hi hg row b
  have eq_res (μ₀ : Representation ℂ R δ) (hres : μ₀.comp iM = δ.ρ) :
      (((μ₀.comp πR).comp (N).subtype).comp (D).subtype) = δ.ρ.comp dR := by
    ext g v
    change μ₀ g.val.val.2 v = δ.ρ (dR g) v
    rw [← typeDSpinRightCartanProjection_compact C CL g,
      ← show (μ₀.comp iM) (dR g) v = μ₀ (iM (dR g)) v from rfl, hres]
  have hs₀ : s ≠ 0 := by rcases hs with h | h <;> norm_num [h]
  have hF := fun i ↦ (hdiff i).1
  have hF' := fun i ↦ (hdiff i).2.1
  have hwq : Function.Surjective wq := fun g ↦ by
    obtain ⟨x, hx⟩ := spinProductNormalizerWeylAction_surjective CL CR g
    exact ⟨QuotientGroup.mk x, hx⟩
  have hI (a : TypeDSpinWeylRows n) : IsIrreducible ((typeDSpinWeylFDRep a).ρ.comp wq) :=
    (irreducible_comp_surjective_iff wq hwq _).mpr (typeDSpinWeylFDRep_irreducible a)
  letI : LieGroup Iₒ ∞ R := typeACoveredCompactLieGroup CR hR
  letI : IsIrreducible δ.ρ := hi
  letI : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ Mc) (Representation.asModule δ.ρ)
  letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  have weightWitness {F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
      (hF : Module.Finite ℂ F) (ν : Representation ℂ R F)
      (hν : IsSmoothFiniteRepresentation (I := Iₒ) hF ν) (Λ : Fin r → ℤ)
      (hw : HasPairedCompactHighestWeight p opp hopp h d hF ν hν
        (fun i ↦ (Λ i : ℂ) / 2)) :
      HasTypeDSpinFactorWeight CR hR hF ν Λ :=
    ⟨hν, opp, hopp, p, h, d, f, hh, hinj, hpos, hpos', hanti, hdiff, hw⟩
  have hb₀ : typeAPetiteLastNegative b 0 = b.val := by
    by_cases H : Even (n + 1)
    · simp [typeAPetiteLastNegative, H]
    · have H' : b.val = false := Bool.eq_false_iff.mpr (fun h ↦ H (b.property h))
      simp [typeAPetiteLastNegative, H, H']
  have exteriorWeights
      (ρ : (CliffordAlgebra.even Q) →ₐ[ℝ] Module.End ℂ δ)
      (hgen : (CR).IsGenuine (evenCliffordCompactRepresentation s e ρ))
      (hvol : ∀ H : Even (n+1), ρ (spinCliffordVolume s (by simpa using H)) =
        ((s : ℂ) ^ r * (-Complex.I) ^ r * (if b.val then -1 else 1)) •
          (1 : Module.End ℂ δ)) (k : ℕ) :
      let u := spinDegreeCorrectionUnit s hs₀ (Fin.last n) k
      let hu := spinDegreeCorrectionUnit_involute s hs₀ (Fin.last n) k
      let ρ' := ρ.comp (evenCliffordConjugation u ((-1 : ℝ)^k) (spinDegreeSign_sq k) hu)
      HasTypeDSpinFactorWeight CR hR inferInstance (evenCliffordCompactRepresentation s e ρ')
        (typeAGenuinePetiteDoubledWeight r 0 (typeAPetiteLastNegative b k)) ∧
      HasTypeDSpinFactorWeight CR hR inferInstance (evenCliffordCompactRepresentation s e ρ)
        (typeAGenuinePetiteDoubledWeight r 0 b.val) := by
    intro u hu ρ'
    let b' : TypeASpinLabel n := ⟨typeAPetiteLastNegative b k, by
      intro H
      by_contra h
      simp [typeAPetiteLastNegative, h] at H⟩
    obtain ⟨hgen', hvol'⟩ := typeDSpinExteriorTargetAction_character C s e hz δ ρ hgen b hvol hs₀ k
    constructor <;> apply weightWitness
    · exact hasPairedCompactHighestWeight_evenCliffordCompact C hp s e hz hx hn hs δ ρ'
        hgen' b' hvol' f hF hF' opp hopp p h hh hinj hpos hpos' hanti hfix d (fun i ↦ (hdiff i).2.2)
    · exact hasPairedCompactHighestWeight_evenCliffordCompact C hp s e hz hx hn hs δ ρ
        hgen b hvol f hF hF' opp hopp p h hh hinj hpos hpos' hanti hfix d (fun i ↦ (hdiff i).2.2)
  cases row with
  | twoRow k =>
    obtain ⟨ν, hν, ν₀, hν₀, hirr, hgen, hres, hlev, hlev₀, hw, hw₀, hiso, _, ⟨T⟩⟩ := H δ hi hg k
    let μ : Representation ℂ (L × R) ν := ν.ρ.comp πR
    let μ₀ : Representation ℂ (L × R) δ := ν₀.comp πR
    have hπ : Function.Surjective πR := fun g ↦ ⟨(1,g), rfl⟩
    refine ⟨FDRep.of (V := ν) μ, μ₀, hν.comp _ contMDiff_snd, hν₀.comp _ contMDiff_snd,
      (irreducible_comp_surjective_iff πR hπ _).mpr hirr, fun v ↦ hgen v, eq_res ν₀ hres,
      hasRepresentationLevelAtMost_typeDSpin_snd CL CR hL hR ν.ρ hν 2 hlev,
      hasRepresentationLevelAtMost_typeDSpin_snd CL CR hL hR ν₀ hν₀ (1 / 2) hlev₀, ?_, ⟨T⟩⟩
    refine ⟨ν, ν₀, weightWitness _ _ hν _ hw, ?_, rfl, ?_⟩
    · have hw₀' : HasPairedCompactHighestWeight p opp hopp h d inferInstance ν₀ hν₀
          (fun i ↦ (typeAGenuinePetiteDoubledWeight r 0 (typeAPetiteLastNegative b 0) i : ℂ) / 2) :=
        hw₀
      exact weightWitness _ _ hν₀ _ (by simpa only [hb₀] using hw₀')
    · change Nonempty (Representation.Equiv
        (Representation.tprod ((Representation.trivial ℂ SO ℂ).comp πL)
          (ν.ρ.comp πR)) μ)
      refine ⟨Representation.Equiv.mk (TensorProduct.lid ℂ ν) fun g ↦ ?_⟩
      apply TensorProduct.ext'
      intro a v
      change a • ν.ρ g.2 v = ν.ρ g.2 (a • v)
      exact (map_smul (ν.ρ g.2) a v).symm
  | exterior k hk =>
    obtain ⟨ρ, hres, hgen, hirr, ⟨hμ₀, hlev₀⟩, hvol⟩ :=
      exists_typeDSpinExteriorInducingAction C hp s e hz hx hs δ hi hg f hF hF' b c hc (hχ δ hi hg)
    let u := spinDegreeCorrectionUnit s hs₀ (Fin.last n) k
    let hu := spinDegreeCorrectionUnit_involute s hs₀ (Fin.last n) k
    let ρ' := ρ.comp (evenCliffordConjugation u ((-1 : ℝ) ^ k) (spinDegreeSign_sq k) hu)
    let τ : Representation ℂ R δ := evenCliffordCompactRepresentation s e ρ'
    let ν₀ : Representation ℂ R δ := evenCliffordCompactRepresentation s e ρ
    let μ₀ : Representation ℂ (L × R) δ := ν₀.comp πR
    let μ : Representation ℂ (L × R) (↥(⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] δ) :=
      Representation.tprod
      ((compactExteriorPowerRepresentation (ι := J) k).comp πL) (τ.comp πR)
    let hτ := isSmoothFiniteRepresentation_evenCliffordCompact s CR hR e ρ'
    have hτl := hasRepresentationLevelAtMost_evenCliffordCompact s CR hR e ρ' hs hx hτ
    obtain ⟨hμ, hμl⟩ := exists_smooth_level_typeDSpinExterior CL CR hL hR k τ hτ hτl
    obtain ⟨T⟩ := nonempty_typeDSpinExteriorNormalizerTensor CL CR s e.toMulEquiv ρ hs₀ (Fin.last n) k hx
    set_option backward.isDefEq.respectTransparency false in
      change Representation.Equiv
        (normalizerTensorRepresentation D (μ₀.comp (N).subtype)
          ((typeDSpinWeylFDRep (.exterior k hk)).ρ.comp wq))
        (μ.comp (N).subtype) at T
    have hRes := eq_res ν₀ hres
    letI : IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) := hRes.symm ▸
      (irreducible_comp_surjective_iff dR (typeDSpinRightCartanProjection_surjective C CL) _).mpr hi
    letI := hI (.exterior k hk)
    set_option backward.isDefEq.respectTransparency false in
      have hμi : Representation.IsIrreducible (k := ℂ) (G := L × R)
          (V := ↥(⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] δ) μ :=
        (typeDSpinRow_irreducible_and_multiplicity (K := L × R)
          (V := ↥(⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] δ) (F := δ)
          (W := typeDSpinWeylFDRep (.exterior k hk)) D (N).subtype μ₀ μ
          ((typeDSpinWeylFDRep (.exterior k hk)).ρ.comp wq) T).1
    have hτg := (typeDSpinExteriorTargetAction_character C s e hz δ ρ hgen b hvol hs₀ k).1
    have hτz (v : δ) : τ (CR).z v = -v := hτg v
    refine ⟨FDRep.of (V := ↥(⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] δ) μ, μ₀, ?_⟩
    simp only [FDRep.of_ρ']
    refine ⟨hμ, hμ₀.comp _ contMDiff_snd, hμi, ?_, hRes, hμl.mono (by norm_num),
      hasRepresentationLevelAtMost_typeDSpin_snd CL CR hL hR ν₀ hμ₀ (1 / 2) hlev₀, ?_, ⟨T⟩⟩
    rotate_left
    · obtain ⟨hwτ, hw₀⟩ := exteriorWeights ρ hgen hvol k
      exact ⟨FDRep.of (V := δ) τ, ν₀, hwτ, hw₀, rfl, ⟨Representation.Equiv.refl μ⟩⟩
    · intro x
      change μ (CL.z, (CR).z) x = -x
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        set_option backward.isDefEq.respectTransparency false in
          exact (@neg_zero (↥(⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] δ) inferInstance).symm
      | tmul x y =>
        change (compactExteriorPowerRepresentation (ι := J) k (CL.proj CL.z) x) ⊗ₜ[ℂ]
          τ (CR).z y = -(x ⊗ₜ[ℂ] y)
        simp only [CL.proj_z, map_one, Module.End.one_apply, hτz, TensorProduct.tmul_neg]
      | add x y hx hy =>
        rw [map_add, hx, hy]
        exact (neg_add x y).symm
  | middle H neg =>
    obtain ⟨ρ, hres, hgen, hirr, ⟨hμ₀, hlev₀⟩, hvol⟩ :=
      exists_typeDSpinExteriorInducingAction C hp s e hz hx hs δ hi hg f hF hF' b c hc (hχ δ hi hg)
    let u := spinDegreeCorrectionUnit s hs₀ (Fin.last n) r
    let hu := spinDegreeCorrectionUnit_involute s hs₀ (Fin.last n) r
    let ρ' := ρ.comp (evenCliffordConjugation u ((-1 : ℝ) ^ r) (spinDegreeSign_sq r) hu)
    let τ : Representation ℂ R δ := evenCliffordCompactRepresentation s e ρ'
    let ν₀ : Representation ℂ R δ := evenCliffordCompactRepresentation s e ρ
    let μ₀ : Representation ℂ (L × R) δ := ν₀.comp πR
    let η : ℂ := if b.val then -1 else 1
    let ε := (-1 : ℂ) ^ r * η
    let cW : ℂ := if neg then -1 else 1
    let σ := cW * ε
    have hη : η * η = 1 := by cases hb : b.val <;> simp [η, hb]
    have hε : ε * ε = 1 := by rw [mul_mul_mul_comm, hη, ← mul_pow]; norm_num
    have hσ : σ * σ = 1 := by rw [mul_mul_mul_comm, hε, mul_one]; cases neg <;> simp [cW]
    have hw : σ * ε = cW := by
      rw [show σ * ε = cW * (ε * ε) by simp only [σ, mul_assoc], hε, mul_one]
    have hk : 2 * r = Fintype.card J := by obtain ⟨m, hm⟩ := H; rw [Fintype.card_fin]; omega
    let a := typeDExteriorSpinHodgePhase r * σ
    let Eσ : Representation ℂ SO (compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule :=
      (compactMiddleExteriorEigenspace («J» := J) r hk a).toRepresentation
    let μ : Representation ℂ (L × R)
        (↥((compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule) ⊗[ℂ] δ) :=
      Representation.tprod (Eσ.comp πL) (τ.comp πR)
    let hτ := isSmoothFiniteRepresentation_evenCliffordCompact s CR hR e ρ'
    have hτl := hasRepresentationLevelAtMost_evenCliffordCompact s CR hR e ρ' hs hx hτ
    obtain ⟨hμ, hμl⟩ := exists_smooth_level_typeDSpinMiddleExterior CL CR hL hR r hk a τ hτ hτl
    obtain ⟨T'⟩ := nonempty_typeDSpinMiddleExteriorNormalizerTensor CL CR s e.toMulEquiv ρ hs₀
      (Fin.last n) r hx hk η σ hη hσ (hvol H)
    have hT := hw ▸ T'
    set_option backward.isDefEq.respectTransparency false in
      change Representation.Equiv
        (normalizerTensorRepresentation D (μ₀.comp (N).subtype)
          ((typeDSpinWeylFDRep (.middle H neg)).ρ.comp wq))
        (μ.comp (N).subtype) at hT
    have hRes := eq_res ν₀ hres
    letI : IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) := hRes.symm ▸
      (irreducible_comp_surjective_iff dR (typeDSpinRightCartanProjection_surjective C CL) _).mpr hi
    letI := hI (.middle H neg)
    set_option backward.isDefEq.respectTransparency false in
      have hμi : Representation.IsIrreducible (k := ℂ) (G := L × R)
          (V := ↥((compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule) ⊗[ℂ] δ) μ :=
        (typeDSpinRow_irreducible_and_multiplicity (K := L × R)
          (V := ↥((compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule) ⊗[ℂ] δ)
          (F := δ) (W := typeDSpinWeylFDRep (.middle H neg)) D (N).subtype μ₀ μ
          ((typeDSpinWeylFDRep (.middle H neg)).ρ.comp wq) hT).1
    have hτg := (typeDSpinExteriorTargetAction_character C s e hz δ ρ hgen b hvol hs₀ r).1
    have hτz (v : δ) : τ (CR).z v = -v := hτg v
    refine ⟨FDRep.of
      (V := ↥((compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule) ⊗[ℂ] δ) μ,
      μ₀, ?_⟩
    simp only [FDRep.of_ρ']
    refine ⟨hμ, hμ₀.comp _ contMDiff_snd, hμi, ?_, hRes, hμl.mono (by norm_num),
      hasRepresentationLevelAtMost_typeDSpin_snd CL CR hL hR ν₀ hμ₀ (1 / 2) hlev₀, ?_, ⟨hT⟩⟩
    rotate_left
    · obtain ⟨hwτ, hw₀⟩ := exteriorWeights ρ hgen hvol r
      have hsign : (if (TypeDSpinTableFiveEntry.exteriorLastNegative
          ⟨.right, b, .middle H neg⟩) then (-1 : ℂ) else 1) = σ := by
        rcases Nat.even_or_odd r with he | ho
        · cases neg <;> cases h : b.val <;>
            simp [TypeDSpinTableFiveEntry.exteriorLastNegative, TypeDSpinTableFiveEntry.spinLastNegative,
              TypeDSpinWeylRows.degree, typeAPetiteLastNegative, H,
              Nat.not_odd_iff_even.mpr he, σ, cW, ε, η, h, he.neg_one_pow]
        · cases neg <;> cases h : b.val <;>
            simp [TypeDSpinTableFiveEntry.exteriorLastNegative, TypeDSpinTableFiveEntry.spinLastNegative,
              TypeDSpinWeylRows.degree, typeAPetiteLastNegative, H, ho, σ, cW, ε, η, h, ho.neg_one_pow]
      have hOrd : typeDSpinTableFiveOrdinaryFactor ⟨.right, b, .middle H neg⟩ =
          FDRep.of (V := (compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule) Eσ := by
        let family (z : ℂ) : FDRep ℂ SO :=
          FDRep.of (V := (compactMiddleExteriorEigenspace («J» := J) r hk
            (typeDExteriorSpinHodgePhase r * z)).toSubmodule)
            (compactMiddleExteriorEigenspace («J» := J) r hk
              (typeDExteriorSpinHodgePhase r * z)).toRepresentation
        change family (if (TypeDSpinTableFiveEntry.exteriorLastNegative
          ⟨.right, b, .middle H neg⟩) then -1 else 1) = family σ
        exact congrArg family hsign
      refine ⟨FDRep.of (V := δ) τ, ν₀, hwτ, hw₀, rfl, ?_⟩
      rw [hOrd]
      simp only [FDRep.of_ρ']
      exact ⟨Representation.Equiv.refl μ⟩
    · intro x
      change μ (CL.z, (CR).z) x = -x
      induction x using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        set_option backward.isDefEq.respectTransparency false in
          exact (@neg_zero
            (↥((compactMiddleExteriorEigenspace («J» := J) r hk a).toSubmodule) ⊗[ℂ] δ)
            inferInstance).symm
      | tmul x y =>
        change Eσ (CL.proj CL.z) x ⊗ₜ[ℂ] τ (CR).z y = -(x ⊗ₜ[ℂ] y)
        simp only [CL.proj_z, map_one, Module.End.one_apply, hτz, TensorProduct.tmul_neg]
      | add x y hx hy =>
        rw [map_add, hx, hy]
        exact (neg_add x y).symm

end Langlands.RealCoveringGroups
