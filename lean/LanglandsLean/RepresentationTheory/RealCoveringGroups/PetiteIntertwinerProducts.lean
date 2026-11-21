import LanglandsLean.RepresentationTheory.RealCoveringGroups.IntertwinerWordOperators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPetiteSimpleIntertwiner

/-!
# Corollary 13.19 on the original compact multiplicity spaces

The home entry is `unitary_shimura.petite_intertwining_formula`.
The hypothesis `hfactor` is the classical standard-intertwiner factorization
(13.12), explicitly accepted as an assumption by the owner. Every simple-factor
formula is proved by Proposition 13.18. The ordinary domain is the existing
`WeylWordRegular`. The hypotheses on `S` specify the standard rank-one family
and its ordinary continuous representative away from its possible pole.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold Classical

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y]

section Compact

variable {G E H V W : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (A K : Subgroup G) [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]
  (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)
local notation "M" => CompactMultiplicity A K (μ₀.comp iM) μ

set_option backward.isDefEq.respectTransparency false in
/-- Corollary 13.19 with either of the rank-one alternatives of Proposition
13.18. The standard factorization (13.12) is the accepted hypothesis `hfactor`.
All simple formulas are conclusions of the previously proved proposition.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem compact_petite_intertwiner_product
    (P : RootPairing ι ℚ X Y)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (h4 : ∀ i, r i (4 * Real.pi) = 1) (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ι → ℝ) (τ : ι → ℚ)
    (hscale : ∀ (i : ι) (z : ℂ), z / ((1 - κ i : ℝ) : ℂ) = (τ i : ℂ) * z)
    (hTwo : ∀ i, (κ i = 0 ∧ r i (2 * Real.pi) = 1) ∨
      (κ i = 1 / 2 ∧ ∀ w : W, μ₀ (r i (2 * Real.pi)) w = -w))
    (n : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hn : ∀ i, iN (n i) = r i (Real.pi / 2))
    (S : ι → ℂ → Module.End ℂ M)
    (hmer : ∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) univ)
    (hreal : ∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r i) μ μ₀ (κ i) s φ.toLinearMap v)
    (hcont : ∀ i z, 1 + (τ i : ℂ) * z ≠ 0 →
      ∀ φ v, ContinuousAt (fun t ↦ (S i t φ) v) z)
    (word : List ι) (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ M)
    (hfactor : ∀ ν, WeylWordRegular P τ word ν →
      T ν = intertwinerWordOperator P S word ν) :
    ∀ ν, WeylWordRegular P τ word ν →
      T ν = weylWordOperator P
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl)
        (fun i ↦ QuotientGroup.mk (n i)) τ word ν := by
  have hsimple (i : ι) (z : ℂ) (hz : 1 + (τ i : ℂ) * z ≠ 0) :
      S i z = normalizedWeylFactor
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
          (QuotientGroup.mk (n i))) ((τ i : ℂ) * z) := by
    have hh := compact_petite_simple_intertwiner A K μ μ₀ hV hμ hW hμ₀
      (r i) (hr i) (h0 i) (hadd i) (h4 i) (hπ i) (hlevel i) (hlevel₀ i)
      (κ i) (hTwo i) (n i) (hn i) (S i) (hmer i) (hreal i)
    simpa only [hscale i] using hh.2 z (by simpa only [hscale i] using hz)
      (hcont i z hz)
  intro ν hν
  rw [hfactor ν hν]
  exact intertwinerWordOperator_eq_weylWordOperator P _ _ τ S hsimple word ν hν

set_option backward.isDefEq.respectTransparency false in
/-- Corollary 13.19(a): the linear case has coefficient one at every root.
The two-pi period is the ordinary rotation period of the linear rank-one group.
The factorization of the standard family is the explicitly assumed (13.12).

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem linear_petite_intertwiner_product
    (P : RootPairing ι ℚ X Y)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (h2 : ∀ i, r i (2 * Real.pi) = 1) (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n : ι → ↥(K ⊓ Subgroup.normalizer A))
    (hn : ∀ i, iN (n i) = r i (Real.pi / 2))
    (S : ι → ℂ → Module.End ℂ M)
    (hmer : ∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) univ)
    (hreal : ∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
      rankOneMultiplicityIntegral (r i) μ μ₀ 0 s φ.toLinearMap v)
    (hcont : ∀ i z, 1 + z ≠ 0 → ∀ φ v, ContinuousAt (fun t ↦ (S i t φ) v) z)
    (word : List ι) (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ M)
    (hfactor : ∀ ν, WeylWordRegular P (fun _ ↦ 1) word ν →
      T ν = intertwinerWordOperator P S word ν) :
    ∀ ν, WeylWordRegular P (fun _ ↦ 1) word ν →
      T ν = weylWordOperator P
        (compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl)
        (fun i ↦ QuotientGroup.mk (n i)) (fun _ ↦ 1) word ν := by
  have h4 (i : ι) : r i (4 * Real.pi) = 1 := by
    rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, hadd, h2, one_mul]
  exact compact_petite_intertwiner_product A K μ μ₀ P hV hμ hW hμ₀
    r hr h0 hadd h4 hπ hlevel hlevel₀ (fun _ ↦ 0) (fun _ ↦ 1)
    (by intros; simp) (fun i ↦ Or.inl ⟨rfl, h2 i⟩) n hn S hmer hreal
    (by simpa using hcont) word T hfactor

end Compact

set_option backward.isDefEq.respectTransparency false in
/-- Corollary 13.19(b) for the original double cover. The coefficient two or
one is determined by the original smooth rank-one map, exactly as in Definition
4.4. Genuineness supplies the kernel action via Proposition 13.18.
Only the standard-intertwiner factorization (13.12) is taken as an assumption.

Blueprint: unitary_shimura.petite_intertwining_formula
-/
theorem original_petite_intertwiner_product
    {G G₀ E H EK HK V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IE : ModelWithCorners ℝ E H} [ChartedSpace H G]
    [Group G₀] (C : RealCoveringGroup.AlgebraicDoubleCover G₀ G)
    (A : Subgroup G) (K₀ : Subgroup G₀)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK (C.preimage K₀)]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [CompleteSpace W]
    (P : RootPairing ι ℚ X Y)
    (μ : Representation ℂ (C.preimage K₀) V)
    (μ₀ : Representation ℂ (C.preimage K₀) W)
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := IK) hW μ₀)
    (hgen : (preimageCover C K₀).IsGenuine μ₀)
    (F : ι → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* G)
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F i))
    (f : ι → RealCoveringGroup.RealSL 2 →* G₀)
    (hd : ∀ i, C.proj.comp (F i) = (f i).comp sl2DoubleCover.proj)
    (r : ι → ℝ → C.preimage K₀) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (r i))
    (h0 : ∀ i, r i 0 = 1) (hadd : ∀ i s t, r i (s + t) = r i s * r i t)
    (hlift : ∀ i t, (r i t : G) =
      F i (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t))
    (hπ : ∀ i, (r i Real.pi : G) ∈ A)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := IK) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := IK) (r i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (n : ι → ↥(C.preimage K₀ ⊓ Subgroup.normalizer A))
    (hn : ∀ i, Subgroup.inclusion
      (inf_le_left : C.preimage K₀ ⊓ Subgroup.normalizer A ≤ C.preimage K₀) (n i) =
        r i (Real.pi / 2)) :
    let metaplectic (i : ι) := IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F i)
    let κ (i : ι) : ℝ := if metaplectic i then 1 / 2 else 0
    let τ (i : ι) : ℚ := if metaplectic i then 2 else 1
    let j := Subgroup.inclusion (inf_le_right : A ⊓ C.preimage K₀ ≤ C.preimage K₀)
    let M := CompactMultiplicity A (C.preimage K₀) (μ₀.comp j) μ
    let σ := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
    ∀ S : ι → ℂ → Module.End ℂ M,
      (∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) univ) →
      (∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
        rankOneMultiplicityIntegral (r i) μ μ₀ (κ i) s φ.toLinearMap v) →
      (∀ i z, 1 + (τ i : ℂ) * z ≠ 0 →
        ∀ φ v, ContinuousAt (fun t ↦ (S i t φ) v) z) →
      ∀ (word : List ι) (T : (Y →ₗ[ℚ] ℂ) → Module.End ℂ M),
        (∀ ν, WeylWordRegular P τ word ν →
          T ν = intertwinerWordOperator P S word ν) →
        ∀ ν, WeylWordRegular P τ word ν →
          T ν = weylWordOperator P σ (fun i ↦ QuotientGroup.mk (n i)) τ word ν := by
  intro metaplectic κ τ j M σ S hmer hreal hcont word T hfactor ν hν
  have hsimple (i : ι) (z : ℂ) (hz : 1 + (τ i : ℂ) * z ≠ 0) :
      S i z = normalizedWeylFactor (σ (QuotientGroup.mk (n i))) ((τ i : ℂ) * z) := by
    have hh := original_petite_simple_intertwiner C A K₀ μ μ₀ hV hμ hW hμ₀ hgen
      (F i) (hF i) (f i) (hd i) (r i) (hr i) (h0 i) (hadd i) (hlift i)
      (hπ i) (hlevel i) (hlevel₀ i) (n i) (hn i) (S i) (hmer i) (hreal i)
    by_cases hm : IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F i)
    all_goals
      simpa [τ, metaplectic, hm] using
        hh.2 z (by simpa [τ, metaplectic, hm] using hz) (hcont i z hz)
  rw [hfactor ν hν]
  exact intertwinerWordOperator_eq_weylWordOperator P σ _ τ S hsimple word ν hν

end Langlands.RealCoveringGroups
