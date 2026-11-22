import LanglandsLean.RepresentationTheory.RealCoveringGroups.CharacterPrincipalSeriesMultiplicityForms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPetiteSimpleFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticCoordinateBounds
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import Mathlib.LinearAlgebra.SymplecticGroup

/-! # Lemma 14.8 for the original normalized metaplectic principal series

Both groups are prescribed connected double covers of the real symplectic
matrix groups. Their inducing types are genuine representations of their
original finite Cartans. The conclusion uses the existing distinguished
subquotient predicate for the actual differentiated normalized principal
series. The real factor and the original Section 13 operators on its actual
compact multiplicity space are retained.

`Multiplicative` regards the additive split Cartan as the codomain of the
logarithm homomorphism. Tensor products are real-to-complex extensions of
scalars. `CM` is notation for the existing compact multiplicity space,
not a newly defined representation or unitarity condition.
The full form-construction clause of Theorem 13.10 is used in addition
to its necessary positivity clause. Its original Hermitian form and compact
Frobenius identification and its literal Haar integral imply the required
long-form symmetry by a proved finite-trace comparison. The original
rank-one family is specified by its normalized integral, meromorphy and
canonical ordinary values. Proposition 13.18 proves its associated-root
factor. The relation `hσ` is the original action formula (10.6), proved by
`compactMultiplicityRepresentation_apply`. Identity (13.9) is not a separate
premise of either original principal-series theorem.
-/

noncomputable section

open RootPairing TauCeti Matrix Module RealCoveringGroup Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct ComplexOrder Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] principalSeriesLieGroup

local notation "bB[" P "," E "," h "]" =>
  (exists_typeB_simple_coroot_pairings P E h).choose
local notation "CM[" C "," S "," K "," δ "," μ "]" =>
  CompactMultiplicity ((C).preimage S) ((C).preimage K) δ μ

variable {ι E₀ E₁ F₀ F₁ V₁ : Type*} {r s₀ : ℕ} [Fintype ι]
  [Group E₀] [TopologicalSpace E₀] [ConnectedSpace E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [FiniteDimensional ℝ F₀] [ChartedSpace F₀ E₀] [LieGroup 𝓘(ℝ, F₀) ∞ E₀]
  [Group E₁] [TopologicalSpace E₁] [ConnectedSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [FiniteDimensional ℝ F₁] [ChartedSpace F₁ E₁] [LieGroup 𝓘(ℝ, F₁) ∞ E₁]
  [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  (C₀ : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin (r + 1 + s₀)) ℝ) E₀)
  (C₁ : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin (r + 1)) ℝ) E₁)
  (hC₀ : IsCoveringMap C₀.proj) (hC₁ : IsCoveringMap C₁.proj)
  (B₀ K₀ S₀ : Subgroup (Matrix.symplecticGroup (Fin (r + 1 + s₀)) ℝ))
  (B₁ K₁ S₁ : Subgroup (Matrix.symplecticGroup (Fin (r + 1)) ℝ))
  (m₀ : C₀.preimage B₀ →* ↥(C₀.preimage S₀ ⊓ C₀.preimage K₀))
  (m₁ : C₁.preimage B₁ →* ↥(C₁.preimage S₁ ⊓ C₁.preimage K₁))
  (log₀ : C₀.preimage B₀ →* Multiplicative (Fin (r + 1 + s₀) → ℝ))
  (log₁ : C₁.preimage B₁ →* Multiplicative (Fin (r + 1) → ℝ))
  (roots₀ : Finset ((Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℝ))
  (roots₁ : Finset ((Fin (r + 1) → ℝ) →ₗ[ℝ] ℝ))
  (δ₀ : Representation ℂ ↥(C₀.preimage S₀ ⊓ C₀.preimage K₀) ℂ)
  (δ₁ : Representation ℂ ↥(C₁.preimage S₁ ⊓ C₁.preimage K₁) ℂ)
  (hδ₀ : (preimageCover C₀ (S₀ ⊓ K₀)).IsGenuine δ₀)
  (hδ₁ : (preimageCover C₁ (S₁ ⊓ K₁)).IsGenuine δ₁)
  (μ₀ : Representation ℂ (C₀.preimage K₀) ℂ)
  (μ₀₁ : Representation ℂ (C₁.preimage K₁) ℂ)
  (μ₁ : Representation ℂ (C₁.preimage K₁) V₁)
  [FiniteDimensional ℂ CM[C₁,S₁,K₁,δ₁,μ₁]]
  (P : RootPairing ι ℝ (Dual ℝ (Fin (r + 1) → ℝ)) (Fin (r + 1) → ℝ))
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  (eRoot : Basis (Fin (r + 1)) ℝ (Dual ℝ (Fin (r + 1) → ℝ)))
  (heB : Set.range P.root = Langlands.RootData.rootSetB eRoot)


local instance originalMetaplecticPrincipalAdd₀
    (ν : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
      m₀ log₀ δ₀ roots₀ ν).toSubmodule := Submodule.addCommGroup (R := ℂ) _
local instance originalMetaplecticPrincipalAdd₁
    (ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ) :
    AddCommGroup (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
      m₁ log₁ δ₁ roots₁ ν).toSubmodule := Submodule.addCommGroup (R := ℂ) _

local instance metaplecticCompactTypeRealModule : Module ℝ V₁ :=
  Module.restrictScalars ℝ ℂ V₁
local instance metaplecticCompactTypeScalarTower : IsScalarTower ℝ ℂ V₁ :=
  IsScalarTower.restrictScalars ℝ ℂ V₁

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [TopologicalSpace HK] (IK : ModelWithCorners ℝ EK HK)
    [ChartedSpace HK (C₁.preimage K₁)]

variable
    (σ : Representation ℂ P.weylGroup CM[C₁,S₁,K₁,δ₁,μ₁])
    (e : (ℂ ⊗[ℝ] (Dual ℝ (Fin (r + 1) → ℝ))) ≃ₗ[ℂ] CM[C₁,S₁,K₁,δ₁,μ₁])
    (h12_5 : ∀ w v,
      e ((P.weylGroupRootRep w).baseChange ℂ v) = σ w (e v))
    [MeasurableSpace (C₁.preimage K₁)]
    (u : Basis (Fin (Module.finrank ℂ V₁)) ℂ V₁)
    (dk : MeasureTheory.Measure (C₁.preimage K₁))
    (E : ∀ ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ,
      μ₁.IntertwiningMap (normalizedPrincipalSeries 𝓘(ℝ, F₁)
        (C₁.preimage B₁) (C₁.preimage K₁) m₁ log₁ δ₁ roots₁ ν).toRepresentation
        ≃ₗ[ℂ] CM[C₁,S₁,K₁,δ₁,μ₁])
    (hE : ∀ ν F v, E ν F v = (F v).val.val (1 : E₁))
    (c : InnerProductSpace.Core ℂ CM[C₁,S₁,K₁,δ₁,μ₁])
    (hc : ∀ f g, c.inner f g =
      ∑ j, ∫ t, inner ℂ (f (μ₁ t (u j))) (g (μ₁ t (u j))) ∂dk)
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, (bB[P,eRoot,heB]).IsPos i →
      ¬ (bB[P,eRoot,heB]).IsPos (P.weylGroupToPerm w₀ i))
    (hδres : δ₁ = μ₀₁.comp (Subgroup.inclusion
      (inf_le_right : C₁.preimage S₁ ⊓ C₁.preimage K₁ ≤ C₁.preimage K₁)))
    (hμ₁ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ V₁) μ₁)
    (hμ₀₁ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ ℂ) μ₀₁)
    (rot : (bB[P,eRoot,heB]).support → ℝ → C₁.preimage K₁)
    (hrot : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot i))
    (hrot₀ : ∀ i, rot i 0 = 1)
    (hadd : ∀ i s t, rot i (s + t) = rot i s * rot i t)
    (h4 : ∀ i, rot i (4 * Real.pi) = 1)
    (hπ : ∀ i, (rot i Real.pi : E₁) ∈ C₁.preimage S₁)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance μ₁ hμ₁
      (rootCompactGenerator (I := IK) (rot i) (hrot₀ i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance μ₀₁ hμ₀₁
      (rootCompactGenerator (I := IK) (rot i) (hrot₀ i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : (bB[P,eRoot,heB]).support → ℝ)
    (hTwo : ∀ i, (κ i = 0 ∧ rot i (2 * Real.pi) = 1) ∨
      (κ i = 1 / 2 ∧ ∀ w : ℂ, μ₀₁ (rot i (2 * Real.pi)) w = -w))
    (n : (bB[P,eRoot,heB]).support →
      ↥(C₁.preimage K₁ ⊓ Subgroup.normalizer (C₁.preimage S₁)))
    (hn : ∀ i, Subgroup.inclusion
      (inf_le_left : C₁.preimage K₁ ⊓ Subgroup.normalizer (C₁.preimage S₁) ≤
        C₁.preimage K₁) (n i) = rot i (Real.pi / 2))
    (hσ : ∀ (i : (bB[P,eRoot,heB]).support) φ v, (σ (RootPairing.weylGroup.ofIdx P i) φ) v =
      μ₀₁ (rot i (Real.pi / 2)) (φ (μ₁ (rot i (-(Real.pi / 2))) v)))
    (S : (bB[P,eRoot,heB]).support → ℂ → Module.End ℂ CM[C₁,S₁,K₁,δ₁,μ₁])
    (hmer : ∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) Set.univ)
    (hreal : ∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (rot i) μ₁ μ₀₁ (κ i) s φ.toLinearMap v)
    (hordinary : ∀ i (z : ℂ), 1 + z / ((1 - κ i : ℝ) : ℂ) ≠ 0 →
      ∀ φ v, (S i z φ) v = toMeromorphicNFAt (fun t ↦ (S i t φ) v) z z)

local notation "Q" => (fun (i : (bB[P,eRoot,heB]).support) (z : ℂ) ↦
  S i (((1 - κ i : ℝ) : ℂ) * z))

variable
    (T : (Dual ℝ (Fin (r + 1) → ℝ)) → Module.End ℂ CM[C₁,S₁,K₁,δ₁,μ₁])
    (h13_12 : ∀ (uL lL : List (bB[P,eRoot,heB]).support),
      wordProd P bB[P,eRoot,heB] uL * wordProd P bB[P,eRoot,heB] lL = w₀ →
      uL.length = (inversions P bB[P,eRoot,heB] (wordProd P bB[P,eRoot,heB] uL)).ncard →
      lL.length = (inversions P bB[P,eRoot,heB] (wordProd P bB[P,eRoot,heB] lL)).ncard →
      uL.length + lL.length = (inversions P bB[P,eRoot,heB] w₀).ncard →
      ∀ q, (∀ i : (bB[P,eRoot,heB]).support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      T q =
        ((reducedWeylFactors P bB[P,eRoot,heB] uL).map (fun f ↦
          S f.1 (((1 - κ f.1 : ℝ) : ℂ) *
            ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P bB[P,eRoot,heB] lL)⁻¹ f.2)) : ℝ) : ℂ)))).prod *
        ((reducedWeylFactors P bB[P,eRoot,heB] lL).map (fun f ↦
          S f.1 (((1 - κ f.1 : ℝ) : ℂ) *
            ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ)))).prod)
    (h13_10 : ∀ (ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ), (∀ H, (ν H).im = 0) →
      (∀ β : (bB[P,eRoot,heB]).support,
        0 ≤ P.toLinearMap (Complex.reLm.comp ν) (P.coroot β)) →
      let I₁ := normalizedPrincipalSeries 𝓘(ℝ, F₁)
        (C₁.preimage B₁) (C₁.preimage K₁) m₁ log₁ δ₁ roots₁ ν
      let dI₁ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₁)
        (C₁.preimage B₁) (C₁.preimage K₁) m₁ log₁ δ₁ roots₁ ν
      (IsUnitarizableDistinguishedConstituent I₁.toRepresentation dI₁ μ₀₁ →
        w₀ • (Complex.reLm.comp ν) = -(Complex.reLm.comp ν) ∧
          ∀ v, 0 ≤ c.inner v (T (Complex.reLm.comp ν) v)) ∧
      (w₀ • (Complex.reLm.comp ν) = -(Complex.reLm.comp ν) →
        let I₂ := normalizedPrincipalSeries 𝓘(ℝ, F₁)
          (C₁.preimage B₁) (C₁.preimage K₁) m₁ log₁ δ₁ roots₁ (-ν)
        ∃ (B : I₁.toSubmodule →ₗ⋆[ℂ] I₁.toSubmodule →ₗ[ℂ] ℂ)
          (L : I₁.toRepresentation.IntertwiningMap I₂.toRepresentation),
          IsInvariantHermitianForm I₁.toRepresentation (realLieAction dI₁) B ∧
          (∀ v w, B v w = ∫ t, inner ℂ (v.val.val (t : E₁))
            ((L w).val.val (t : E₁)) ∂dk) ∧
          T (Complex.reLm.comp ν) = (E (-ν)).toLinearMap.comp
            ((IntertwiningMap.llcomp μ₁ I₁.toRepresentation I₂.toRepresentation L).comp
              (E ν).symm.toLinearMap)))

include hC₀ hC₁ hδ₀ hδ₁ hE hc h12_5 hw₀ hδres hμ₁ hμ₀₁
  hrot hrot₀ hadd h4 hπ hlevel hlevel₀ hTwo hn hσ hmer hreal hordinary h13_12 h13_10 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Lemma 14.8 for the original distinguished subquotient of the normalized
principal series of the prescribed connected symplectic double cover.
The real factor uses its original genuine inducing type and its actual
compact multiplicity. Both pseudospherical choices have the same conclusion.

Blueprint: unitary_shimura.metaplectic_coordinate_bound
-/
theorem lemma148_original_metaplectic
    (ν₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
    (x : Fin (r + 1) → ℝ) (z : Fin s₀ → ℂ)
    (hcoordinates : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : (∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i) →
      (∀ i, (z i).im ≠ 0) →
      IsUnitarizableDistinguishedConstituent
        (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀) μ₀ →
      ∃ ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) ∧
        (∀ i, eRoot.equivFun (Complex.reLm.comp ν) i = x i) ∧
        IsUnitarizableDistinguishedConstituent
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν).toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν) μ₀₁)
    (hbad : 1 / 2 < x (Fin.last r) ∨ ∃ i : Fin r, 1 < x i.castSucc - x i.succ) :
    ¬ IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀) μ₀ := by
  classical
  have h13_7_19 (i : (bB[P,eRoot,heB]).support) (z : ℝ) (hz : 0 ≤ z) :
      Q i (z : ℂ) = normalizedWeylFactor (σ (RootPairing.weylGroup.ofIdx P i)) (z : ℂ) := by
    have hreflect : compactMultiplicityRepresentation (μ := μ₁) (μ₀ := μ₀₁) hδres.symm
        (QuotientGroup.mk (n i)) = σ (RootPairing.weylGroup.ofIdx P i) := by
      ext φ v
      change compactMultiplicityRepresentation (μ := μ₁) (μ₀ := μ₀₁) hδres.symm
        (QuotientGroup.mk (n i)) φ v = (σ (RootPairing.weylGroup.ofIdx P i) φ) v
      rw [compactMultiplicityRepresentation_apply]
      have hneg : Subgroup.inclusion
          (inf_le_left : C₁.preimage K₁ ⊓ Subgroup.normalizer (C₁.preimage S₁) ≤
            C₁.preimage K₁) ((n i)⁻¹) = rot i (-(Real.pi / 2)) := by
        rw [map_inv, hn]
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← hadd, neg_add_cancel, hrot₀]
      rw [hn, hneg]
      exact (hσ i φ v).symm
    ext φ v
    change (S i (((1 - κ i : ℝ) : ℂ) * (z : ℂ)) φ) v = _
    rw [← Complex.ofReal_mul]
    have hκne : ((1 - κ i : ℝ) : ℂ) ≠ 0 := by
      rcases (hTwo i).imp And.left And.left with h | h <;> rw [h] <;> norm_num
    have hscale : ((((1 - κ i) * z : ℝ) : ℂ) / ((1 - κ i : ℝ) : ℂ)) = (z : ℂ) := by
      rw [Complex.ofReal_mul]
      exact mul_div_cancel_left₀ _ hκne
    have hden : 1 + ((((1 - κ i) * z : ℝ) : ℂ) / ((1 - κ i : ℝ) : ℂ)) ≠ 0 := by
      rw [hscale]
      exact_mod_cast (show (1 : ℝ) + z ≠ 0 by linarith)
    rw [hordinary i _ hden]
    have hh := associated_compact_petite_simple_intertwiner_ordinary_of_extension
      (C₁.preimage S₁) (C₁.preimage K₁) μ₁ μ₀₁ inferInstance hμ₁ inferInstance hμ₀₁
      (rot i) (hrot i) (hrot₀ i) (hadd i) (h4 i) (hπ i) (hlevel i) (hlevel₀ i)
      (κ i) (hTwo i) (n i) (hn i) δ₁ hδres.symm (S i) (hmer i) (hreal i) z hz φ v
    simpa only [hreflect, IntertwiningMap.toLinearMap_apply] using hh
  intro hu₀
  obtain ⟨ν, hreal, hcoords, hu⟩ := h8 hcoordinates hz hu₀
  let hB := exists_typeB_simple_coroot_pairings P eRoot heB
  let b := hB.choose
  let s := hB.choose_spec.choose
  have hpair := hB.choose_spec.choose_spec
  let q := Complex.reLm.comp ν
  have hdom (β : b.support) : 0 ≤ P.toLinearMap q (P.coroot β) := by
    rw [← s.symm_apply_apply β]
    refine Fin.lastCases ?_ (fun i ↦ ?_) (s β)
    · rw [hpair.2.2.2, hcoords]
      positivity
    · rw [hpair.2.2.1, hcoords, hcoords]
      exact sub_nonneg.mpr (horder i)
  obtain ⟨hopp, hpos⟩ := (h13_10 ν hreal hdom).1 hu
  have hlong (p : Dual ℝ (Fin (r + 1) → ℝ))
      (hdp : ∀ β : b.support, 0 ≤ P.toLinearMap p (P.coroot β))
      (hop : w₀ • p = -p) : ∀ x y, c.inner x (T p y) = star (c.inner y (T p x)) := by
    let η : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ := (Algebra.linearMap ℝ ℂ).comp p
    have hre : ∀ H, (η H).im = 0 := by intro H; simp [η]
    have hp : Complex.reLm.comp η = p := by ext H; simp [η]
    have hηdom : ∀ β : (bB[P,eRoot,heB]).support,
        0 ≤ P.toLinearMap (Complex.reLm.comp η) (P.coroot β) := by
      simpa only [hp] using hdp
    obtain ⟨B, L, hB, hform, hT⟩ :=
      (h13_10 η hre hηdom).2 (by simpa only [hp] using hop)
    have hh := character_principalSeries_multiplicity_forms
      (IG := 𝓘(ℝ, F₁)) (S := C₁.preimage S₁) (B := C₁.preimage B₁)
      (K := C₁.preimage K₁) (m := m₁) (logA := log₁) (δ := δ₁) (roots := roots₁)
      μ₁ u dk E c hE hc η (-η) L B hB hform
    have ht : T p = (E (-η)).toLinearMap.comp
        ((IntertwiningMap.llcomp μ₁
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ η).toRepresentation
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ (-η)).toRepresentation L).comp
          (E η).symm.toLinearMap) := by simpa only [hp] using hT
    simpa only [← ht] using hh.2.1
  have hb (β : b.support) : P.toLinearMap q (P.coroot β) ≤ 1 := by
    by_contra hh
    exact reflection_multiplicity_fpp_obstruction P b σ e h12_5 c w₀ hw₀ Q h13_7_19
      T hlong h13_12 q hdom hopp ⟨β, lt_of_not_ge hh⟩ hpos
  rcases hbad with hlast | ⟨i, hgap⟩
  · have hh := hb (s.symm (Fin.last r))
    rw [hpair.2.2.2, hcoords] at hh
    linarith
  · have hh := hb (s.symm i.castSucc)
    rw [hpair.2.2.1, hcoords, hcoords] at hh
    exact (not_le_of_gt hgap) hh

include hC₀ hC₁ hδ₀ hδ₁ hE hc h12_5 hw₀ hδres hμ₁ hμ₀₁
  hrot hrot₀ hadd h4 hπ hlevel hlevel₀ hTwo hn hσ hmer hreal hordinary h13_12 h13_10 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The weak largest-real-coordinate bound for the original genuine
normalized principal series, with its distinguished subquotient retained.
Equality is permitted.

Blueprint: unitary_shimura.metaplectic_coordinate_bound
-/
theorem lemma148_original_first_real_coordinate_le
    (ν₀ : (Fin (r + 1 + s₀) → ℝ) →ₗ[ℝ] ℂ)
    (x : Fin (r + 1) → ℝ) (z : Fin s₀ → ℂ)
    (hcoordinates : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc)
    (hnonneg : 0 ≤ x (Fin.last r))
    (h8 : (∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (x j : ℂ)) z i) →
      (∀ i, (z i).im ≠ 0) →
      IsUnitarizableDistinguishedConstituent
        (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
          m₀ log₀ δ₀ roots₀ ν₀) μ₀ →
      ∃ ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) ∧
        (∀ i, eRoot.equivFun (Complex.reLm.comp ν) i = x i) ∧
        IsUnitarizableDistinguishedConstituent
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν).toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ ν) μ₀₁)
    (hu₀ : IsUnitarizableDistinguishedConstituent
      (normalizedPrincipalSeries 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀).toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F₀) (C₀.preimage B₀) (C₀.preimage K₀)
        m₀ log₀ δ₀ roots₀ ν₀) μ₀) :
    x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ) := by
  classical
  have h13_7_19 (i : (bB[P,eRoot,heB]).support) (z : ℝ) (hz : 0 ≤ z) :
      Q i (z : ℂ) = normalizedWeylFactor (σ (RootPairing.weylGroup.ofIdx P i)) (z : ℂ) := by
    have hreflect : compactMultiplicityRepresentation (μ := μ₁) (μ₀ := μ₀₁) hδres.symm
        (QuotientGroup.mk (n i)) = σ (RootPairing.weylGroup.ofIdx P i) := by
      ext φ v
      change compactMultiplicityRepresentation (μ := μ₁) (μ₀ := μ₀₁) hδres.symm
        (QuotientGroup.mk (n i)) φ v = (σ (RootPairing.weylGroup.ofIdx P i) φ) v
      rw [compactMultiplicityRepresentation_apply]
      have hneg : Subgroup.inclusion
          (inf_le_left : C₁.preimage K₁ ⊓ Subgroup.normalizer (C₁.preimage S₁) ≤
            C₁.preimage K₁) ((n i)⁻¹) = rot i (-(Real.pi / 2)) := by
        rw [map_inv, hn]
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← hadd, neg_add_cancel, hrot₀]
      rw [hn, hneg]
      exact (hσ i φ v).symm
    ext φ v
    change (S i (((1 - κ i : ℝ) : ℂ) * (z : ℂ)) φ) v = _
    rw [← Complex.ofReal_mul]
    have hκne : ((1 - κ i : ℝ) : ℂ) ≠ 0 := by
      rcases (hTwo i).imp And.left And.left with h | h <;> rw [h] <;> norm_num
    have hscale : ((((1 - κ i) * z : ℝ) : ℂ) / ((1 - κ i : ℝ) : ℂ)) = (z : ℂ) := by
      rw [Complex.ofReal_mul]
      exact mul_div_cancel_left₀ _ hκne
    have hden : 1 + ((((1 - κ i) * z : ℝ) : ℂ) / ((1 - κ i : ℝ) : ℂ)) ≠ 0 := by
      rw [hscale]
      exact_mod_cast (show (1 : ℝ) + z ≠ 0 by linarith)
    rw [hordinary i _ hden]
    have hh := associated_compact_petite_simple_intertwiner_ordinary_of_extension
      (C₁.preimage S₁) (C₁.preimage K₁) μ₁ μ₀₁ inferInstance hμ₁ inferInstance hμ₀₁
      (rot i) (hrot i) (hrot₀ i) (hadd i) (h4 i) (hπ i) (hlevel i) (hlevel₀ i)
      (κ i) (hTwo i) (n i) (hn i) δ₁ hδres.symm (S i) (hmer i) (hreal i) z hz φ v
    simpa only [hreflect, IntertwiningMap.toLinearMap_apply] using hh
  obtain ⟨ν, hreal, hcoords, hu⟩ := h8 hcoordinates hz hu₀
  let hB := exists_typeB_simple_coroot_pairings P eRoot heB
  let b := hB.choose
  let s := hB.choose_spec.choose
  have hpair := hB.choose_spec.choose_spec
  let q := Complex.reLm.comp ν
  have hdom (β : b.support) : 0 ≤ P.toLinearMap q (P.coroot β) := by
    rw [← s.symm_apply_apply β]
    refine Fin.lastCases ?_ (fun i ↦ ?_) (s β)
    · rw [hpair.2.2.2, hcoords]
      positivity
    · rw [hpair.2.2.1, hcoords, hcoords]
      exact sub_nonneg.mpr (horder i)
  obtain ⟨hopp, hpos⟩ := (h13_10 ν hreal hdom).1 hu
  have hlong (p : Dual ℝ (Fin (r + 1) → ℝ))
      (hdp : ∀ β : b.support, 0 ≤ P.toLinearMap p (P.coroot β))
      (hop : w₀ • p = -p) : ∀ x y, c.inner x (T p y) = star (c.inner y (T p x)) := by
    let η : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ := (Algebra.linearMap ℝ ℂ).comp p
    have hre : ∀ H, (η H).im = 0 := by intro H; simp [η]
    have hp : Complex.reLm.comp η = p := by ext H; simp [η]
    have hηdom : ∀ β : (bB[P,eRoot,heB]).support,
        0 ≤ P.toLinearMap (Complex.reLm.comp η) (P.coroot β) := by
      simpa only [hp] using hdp
    obtain ⟨B, L, hB, hform, hT⟩ :=
      (h13_10 η hre hηdom).2 (by simpa only [hp] using hop)
    have hh := character_principalSeries_multiplicity_forms
      (IG := 𝓘(ℝ, F₁)) (S := C₁.preimage S₁) (B := C₁.preimage B₁)
      (K := C₁.preimage K₁) (m := m₁) (logA := log₁) (δ := δ₁) (roots := roots₁)
      μ₁ u dk E c hE hc η (-η) L B hB hform
    have ht : T p = (E (-η)).toLinearMap.comp
        ((IntertwiningMap.llcomp μ₁
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ η).toRepresentation
          (normalizedPrincipalSeries 𝓘(ℝ, F₁) (C₁.preimage B₁) (C₁.preimage K₁)
            m₁ log₁ δ₁ roots₁ (-η)).toRepresentation L).comp
          (E η).symm.toLinearMap) := by simpa only [hp] using hT
    simpa only [← ht] using hh.2.1
  have hb (β : b.support) : P.toLinearMap q (P.coroot β) ≤ 1 := by
    by_contra hh
    exact reflection_multiplicity_fpp_obstruction P b σ e h12_5 c w₀ hw₀ Q h13_7_19
      T hlong h13_12 q hdom hopp ⟨β, lt_of_not_ge hh⟩ hpos
  have hgap (i : Fin r) : x i.castSucc - x i.succ ≤ 1 := by
    have hh := hb (s.symm i.castSucc)
    rw [hpair.2.2.1, hcoords, hcoords] at hh
    exact hh
  have hlast : x (Fin.last r) ≤ 1 / 2 := by
    have hh := hb (s.symm (Fin.last r))
    rw [hpair.2.2.2, hcoords] at hh
    linarith
  exact typeB_first_coordinate_le x hgap hlast

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.lemma148_original_metaplectic
#print axioms Langlands.RealCoveringGroups.lemma148_original_first_real_coordinate_le
