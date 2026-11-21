import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinSingleFactorNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum

/-! # The two-row Specht representations in the covering type D table -/

noncomputable section

open CategoryTheory LieAlgebra Matrix RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ}

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "A" => specialLinearDiagonalCartan J
local notation "M" => A ⊓ K
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "W" => evenSignedPermutation (ι := J)

section Level

variable {L V : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
local notation "γ" => typeACoveredCompactPlaneRotation C hp
local notation "h₀" => typeACoveredCompactPlaneRotation_zero C hp
local notation "Z" => fun e ↦ rootCompactGenerator (I := Iₒ) (γ e) (h₀ e)

set_option backward.isDefEq.respectTransparency false in
/-- A bound on the spectrum for one lifted coordinate plane holds for every
lifted coordinate plane. -/
theorem hasRepresentationLevelAtMost_typeACoveredCompact_allPlanes
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hs : IsSmoothFiniteRepresentation (I := Iₒ) hV ρ)
      (e₀ : U) (c : ℝ) (hc : 0 ≤ c),
      (∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hs (Z e₀)).HasEigenvalue z →
        ‖z‖ ≤ c) → HasRepresentationLevelAtMost hV ρ hs Z c := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hs e₀ c hc hl
  refine ⟨hc, fun e ↦ ?_⟩
  obtain ⟨a, u, hu, ha⟩ := exists_typeACompactPlaneRotation_conjugate e₀ e
  obtain ⟨g, hg⟩ := C.surjective a
  have ht : ∀ t, γ e t = g * γ e₀ (u * t) * g⁻¹ := by
    let f : ℝ → L := fun t ↦ g * γ e₀ (u * t) * g⁻¹
    have hf : Continuous f :=
      (continuous_const.mul ((γ e₀).continuous.comp (continuous_const.mul continuous_id))).mul
        continuous_const
    have hm : C.proj ∘ γ e = C.proj ∘ f := by
      funext t
      simpa only [Function.comp_apply, f, map_mul, map_inv, hg,
        typeACoveredCompactPlaneRotation_proj] using ha t
    have he : γ e 0 = f 0 := by simp [f, h₀]
    exact congrFun (hp.eq_of_comp_eq (γ e).continuous hf (a := (0 : ℝ)) hm he)
  exact rotationSpectralNormBound_of_conjugate_time_sign hV ρ hs (γ e₀) (γ e)
    (contMDiff_typeACoveredCompactPlaneRotation C hp e₀)
    (contMDiff_typeACoveredCompactPlaneRotation C hp e) (h₀ e₀) (h₀ e) g u hu ht c hl

end Level

section Rows

variable {E L : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [ConnectedSpace E] [Group L]
  (C : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ))
  (pL : L →* Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)

local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "Cc" => preimageCover C M
local notation "pR" => AlgebraicDoubleCover.proj (typeACompactOrthogonalCover C)
local notation "N" => Subgroup.comap (MonoidHom.prodMap pL pR) Nₘ
local notation "w" => typeDSpinNormalizerWeylAction C pL
local notation "D" => MonoidHom.ker w
local notation "q" => MonoidHom.comp (MonoidHom.snd L Kc) (Subgroup.subtype N)
local notation "Co" => typeACompactOrthogonalCover C
local notation "ho" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "γ" => typeACoveredCompactPlaneRotation Co ho
local notation "Z" => fun e : U ↦ rootCompactGenerator (I := Iₒ) (γ e)
  (typeACoveredCompactPlaneRotation_zero Co ho e)
local notation "iM" => Subgroup.inclusion (show Mc ≤ Kc from fun _ h ↦ h.2)

private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option quotPrecheck false in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every inducing class of the right spin factor, Lemma 12.2 produces
the highest weight and the contravariant multiplicity of the single-factor
row. The level bounds apply to all normalized coordinate-plane rotations. -/
theorem exists_typeDSpinRightSingleFactorRows (hn : 2 ≤ n) (hpL : Function.Surjective pL) :
    letI := typeACoveredCompactChartedSpace Co ho
    letI := typeACoveredCompactLieGroup Co ho
    ∃ (opp : J → J) (hopp : Function.Involutive opp) (p : Fin r ↪ J) (h : J → ℝ)
      (d : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ Kc) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (label : GenuineFiniteCartanClasses Cc ≃ TypeASpinLabel n)
      (f : Fin r → U) (c : Even (n + 1) → Mc),
    (∀ i, h (opp i) = -h i) ∧ Function.Injective h ∧
    (∀ i, 0 < h (p i)) ∧ (∀ i, 0 < h i → ∃ j, p j = i) ∧ StrictAnti (h ∘ p) ∧
    ((∃ i, opp i = i) → Odd (n + 1)) ∧
    (∀ i : Fin r, f i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false) ∧
      f i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true) ∧
      d (Complex.I ⊗ₜ[ℝ] Z (f i)) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
    (∀ H, iM (c H) = ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (f i) Real.pi)).prod) ∧
    (∀ (δ : FDRep ℂ Mc) (hi : IsIrreducible δ.ρ) (hg : (Cc).IsGenuine δ.ρ)
      (H : Even (n + 1)) (v : δ),
      δ.ρ (c H) v = ((-Complex.I) ^ r *
        (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v) ∧
    ∀ (δ : FDRep ℂ Mc) (hi : IsIrreducible δ.ρ) (hg : (Cc).IsGenuine δ.ρ)
      (k : Fin (r + 1)),
    let b := label (Quotient.mk _ ⟨δ, hi, hg⟩)
    ∃ (μ : FDRep ℂ Kc) (hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ.ρ)
      (μ₀ : Representation ℂ Kc δ)
      (hs₀ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ₀),
    IsIrreducible μ.ρ ∧ (Co).IsGenuine μ.ρ ∧ μ₀.comp iM = δ.ρ ∧
    HasRepresentationLevelAtMost inferInstance μ.ρ hs Z 2 ∧
    HasRepresentationLevelAtMost inferInstance μ₀ hs₀ Z (1 / 2) ∧
    HasPairedCompactHighestWeight p opp hopp h d inferInstance μ.ρ hs
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r k.val (typeAPetiteLastNegative b k.val) i : ℂ) / 2) ∧
    HasPairedCompactHighestWeight p opp hopp h d inferInstance μ₀ hs₀
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r 0 (typeAPetiteLastNegative b 0) i : ℂ) / 2) ∧
    IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.ρ.comp iM)) (Representation.asModule δ.ρ) ∧
    Nonempty (Representation.Equiv (normalizerMultiplicityRepresentation D (μ.ρ.comp q) (μ₀.comp q))
      ((typeATwoRowFDRep n k.val).ρ.comp ((SemidirectProduct.rightHom.comp (W).subtype).comp
        (QuotientGroup.kerLift w)))) ∧
    Nonempty (Representation.Equiv (normalizerTensorRepresentation D (μ₀.comp q)
      ((typeATwoRowFDRep n k.val).ρ.comp ((SemidirectProduct.rightHom.comp (W).subtype).comp
        (QuotientGroup.kerLift w)))) (μ.ρ.comp q)) := by
  letI := typeACoveredCompactChartedSpace Co ho
  letI := typeACoveredCompactLieGroup Co ho
  classical
  obtain ⟨ι, e, opp, hopp, p, h, d, label, F, a₀, c, hplanes, hh, hInj, hpos, hp', hanti, hfix,
    hdiff, hc, hχ, H⟩ :=
    exists_typeA_genuine_petite_compact_classification C hp (by omega : 1 ≤ n)
  refine ⟨opp, hopp, p, h, d, label, e ∘ a₀, c, hh, hInj, hpos, hp', hanti, hfix,
    hdiff, hc, hχ, ?_⟩
  intro δ hi hg k
  obtain ⟨μ, hs, μ₀, hs₀, hδ, _, hlevel₀, hwt₀, hwt, _, hiso, ⟨Ew⟩, ⟨Tw⟩⟩ := H δ hi hg k
  let i₀ : J := ⟨0, by omega⟩
  let i₁ : J := ⟨1, by omega⟩
  have h₀₁ : i₀ ≠ i₁ := by
    intro heq
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val heq)
  obtain ⟨a, -, -⟩ := hplanes i₀ i₁ h₀₁
  obtain ⟨hgen, hirr, hs', hlevel⟩ := μ.property
  have hl : HasRepresentationLevelAtMost inferInstance μ.obj.ρ hs Z 2 :=
    hasRepresentationLevelAtMost_typeACoveredCompact_allPlanes Co ho _ μ.obj.ρ hs
      (e a) 2 hlevel.1 (hlevel.2 a)
  have hl₀ : HasRepresentationLevelAtMost inferInstance μ₀ hs₀ Z (1 / 2) :=
    hasRepresentationLevelAtMost_typeACoveredCompact_allPlanes Co ho _ μ₀ hs₀
      (e a) (1 / 2) hlevel₀.1 (hlevel₀.2 a)
  have hgen' : (Co).IsGenuine μ.obj.ρ := by
    intro v
    change μ.obj.ρ ((preimageCover C K).z) v = -v
    exact hgen v
  let Eₐ := (compactMultiplicityRepresentationEquivNormalizer (μ := μ.obj.ρ) hδ).trans Ew
  exact ⟨μ.obj, hs, μ₀, hs₀, hirr, hgen', hδ, hl, hl₀, hwt, hwt₀, hiso,
    ⟨typeDSpinSingleFactorMultiplicityEquiv C pL hpL μ.obj.ρ μ₀ _ Eₐ⟩,
    ⟨typeDSpinSingleFactorTensorEquiv C pL μ.obj.ρ μ₀ _ Tw⟩⟩

end Rows

end Langlands.RealCoveringGroups
