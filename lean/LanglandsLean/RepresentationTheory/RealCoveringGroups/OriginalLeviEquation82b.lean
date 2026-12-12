import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteLeviBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiFactorOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviGenuineSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRootLengthRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRootConjugation
import Mathlib.LinearAlgebra.DirectSum.Basis

/-! # The covering-side Levi equivalence with prescribed simple factors -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule Langlands.RootData
open RealCoveringGroup Representation
open scoped Classical ContDiff DirectSum Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "Tangent" E:arg G:arg => GroupLieAlgebra (Chart E) G
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional


/-- The full compact coefficient of a nonsplit factor retains its
normalized rotations, genuine central sign, and Cartan endpoint
condition.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev OriginalLeviFullCompactData
    {H Q EK I V : Type*} [Group H] [Group Q] [TopologicalSpace Q]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover H Q) (B K : Subgroup H) (r : I → ℝ → H)
    (σ : Representation ℂ (D.preimage (B ⊓ K)) V)
    (η : Representation ℂ (D.preimage K) V) : Prop :=
  σ (preimageCover D (B ⊓ K)).z = -1 ∧
  ∃ cl : ChartedSpace EK (D.preimage K), letI := cl
  ∃ lg : LieGroup 𝓘(ℝ, EK) ∞ (D.preimage K), letI := lg
  ∃ (rot : I → ℝ → D.preimage K) (h₀ : ∀ i, rot i 0 = 1)
    (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance η),
    (∀ i, Continuous (rot i)) ∧
    (∀ i t, D.proj (rot i t) = r i t) ∧
    (∀ i, ∃ x : D.preimage (B ⊓ K),
      Subgroup.inclusion (Subgroup.comap_mono inf_le_right) x = rot i Real.pi ∧
      ¬ Module.End.HasEigenvalue (σ x) (-1)) ∧
    HasRepresentationLevelAtMost inferInstance η hη
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, EK)) (rot i) (h₀ i)) (1 / 2)

/-- The prescribed simple-factor pullback splits when the component
has no metaplectic simple root. In the other case it is identified
over the simple group with its prescribed connected double cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev OriginalLeviFactorCoverCases
    {G H X W : Type*} [Group G] [Group H] [Group X] [Group W]
    [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace W]
    (C : AlgebraicDoubleCover G X) (D : AlgebraicDoubleCover H W)
    (f : H →* G) (metaplectic : Prop) : Prop :=
  let E := doubleCoverPullbackSubgroup C f
  let q := (doubleCoverPullback C f).proj
  (¬ metaplectic → ∃ s : H →* E, Continuous s ∧ q.comp s = MonoidHom.id H) ∧
  (metaplectic → ∃ e : E ≃ₜ* W,
    (∀ x, D.proj (e x) = q x) ∧ e (doubleCoverPullback C f).z = D.z)

section

variable {ι G X : Type} [Fintype ι] [decIndex : DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  (C : AlgebraicDoubleCover G X) (B L : Subgroup G) (θ : MulAut G)
  {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  (u : ∀ i, H i →* L)

set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
set_option quotPrecheck false in
local notation "L̃" => C.preimage L
set_option quotPrecheck false in
local notation "BL" => B.subgroupOf L
set_option quotPrecheck false in
local notation "KL" => (K).subgroupOf L
set_option quotPrecheck false in
local notation "B̃L" => (preimageCover C L).preimage BL
set_option quotPrecheck false in
local notation "K̃L" => (preimageCover C L).preimage KL
set_option quotPrecheck false in
local notation "f" => (fun i ↦ L.subtype.comp (u i))
local notation "D[" i "]" => doubleCoverPullback C (f i)
local notation "Q[" i "]" => doubleCoverPullbackSubgroup C (f i)
local notation "B[" i "]" => B.comap (f i)
set_option quotPrecheck false in
local notation "K[" i "]" => (K).comap (f i)
set_option quotPrecheck false in
local notation "B̃[" i "]" => (D[i]).preimage (B[i])
set_option quotPrecheck false in
local notation "K̃[" i "]" => (D[i]).preimage (K[i])
local notation "M̃[" i "]" => ((B̃[i]) ⊓ (K̃[i]) : Subgroup (Q[i]))

/-- Equation (8.2)(b) for the exact normalized inducing actions.
The Levi retraction and the simple-factor retractions project to the
original linear retractions. The comparison holds for every choice
of irreducible constituents of the restricted finite Cartan types.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
abbrev OriginalLeviEquation82b
    {E_L V U : Type} {F A EK I : ι → Type}
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, NormedAddCommGroup (EK i)] [∀ i, NormedSpace ℝ (EK i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [ChartedSpace E_L L] [LieGroup (Chart E_L) ∞ L]
    (hC : IsTopologicalDoubleCover C) (hf : ∀ i, Continuous (f i))
    (m_L : BL →* ↥(BL ⊓ KL)) (m : ∀ i, B[i] →* ↥(B[i] ⊓ K[i]))
    (ℓ : B →* Multiplicative V) (ℓH : ∀ i, B[i] →* Multiplicative (A i))
    (r₀ : Finset (V →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (νV : V →ₗ[ℝ] ℂ) (Z : Submodule ℝ V) (d : ∀ i, A i →L[ℝ] V)
    (κ : Representation ℂ (C.preimage K) U)
    (rotProj : ∀ i, I i → ℝ → H i) : Prop :=
    let p_L := C.proj.subgroupComap L
    let hcov := preimage_proj_isCoveringMap C L hC
    letI : ChartedSpace E_L L̃ := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
    letI : LieGroup (Chart E_L) ∞ L̃ := localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
    let κ₀ := κ.comp (L̃.subtype.subgroupComap (C.preimage K))
    let δ₀ := κ₀.comp (Subgroup.inclusion (show B̃L ⊓ K̃L ≤ K̃L from inf_le_right))
    let ℓ₀ := ℓ.comp ((C.proj.comp L̃.subtype).subgroupComap B)
    let jM (i : ι) : ↥(M̃[i]) →* C.preimage (B ⊓ K) :=
      doubleCoverPullbackPreimageToAmbient C (f i) (B ⊓ K)
    let δ := κ.comp (Subgroup.inclusion (show C.preimage (B ⊓ K) ≤ C.preimage K from
      Subgroup.comap_mono inf_le_right))
    (∀ i x, (νV (d i x)).im = 0) ∧
    ∃ m₀ : B̃L →* ↥(B̃L ⊓ K̃L),
      Continuous m₀ ∧ (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) ∧
      (p_L.subgroupComap (BL ⊓ KL)).comp m₀ = m_L.comp (p_L.subgroupComap BL) ∧
      (∃ T : ∀ i, Subrepresentation (δ.comp (jM i)), ∀ i, IsIrreducible (T i).toRepresentation) ∧
      ∀ (T : ∀ i, Subrepresentation (δ.comp (jM i))),
      (∀ i, IsIrreducible (T i).toRepresentation) →
      ∃ (mF : ∀ i, B̃[i] →* ↥(M̃[i])) (η : ∀ i, Representation ℂ (K̃[i]) (T i).toSubmodule),
        (∀ i, Continuous (mF i)) ∧
        (∀ i, ConnectedSpace (mF i).ker) ∧
        (∀ i, (mF i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (M̃[i])) ∧
        (∀ i, ((D[i]).proj.subgroupComap (B[i] ⊓ K[i])).comp (mF i) =
          (m i).comp ((D[i]).proj.subgroupComap (B[i]))) ∧
        (∀ i, (η i).comp (Subgroup.inclusion (show M̃[i] ≤ K̃[i] from inf_le_right)) = (T i).toRepresentation) ∧
        let factorTest (i : ι) : Prop :=
          let hP := (isTopologicalDoubleCover_doubleCoverPullback C (f i) hC
            (hf i)).isLocalHomeomorph
          letI : ChartedSpace (F i) (Q[i]) := localHomeomorphPullbackChartedSpace hP
          letI : LieGroup (Chart (F i)) ∞ (Q[i]) := localHomeomorphPullback_lieGroup (D[i]).proj hP
          let ℓF := (ℓH i).comp ((D[i]).proj.subgroupComap (B[i]))
          let νF := νV.comp (d i).toLinearMap
          let PF := normalizedPrincipalSeries (Chart (F i)) (B̃[i]) (K̃[i]) (mF i) ℓF
            (T i).toRepresentation (r i) νF
          let : AddCommGroup PF.toSubmodule := Submodule.addCommGroup (R := ℂ) PF.toSubmodule
          IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (Q[i])) PF.toRepresentation
            (normalizedPrincipalSeriesLieAction (Chart (F i)) (B̃[i]) (K̃[i])
              (mF i) ℓF (T i).toRepresentation (r i) νF) (η i)
        (∀ i, ConnectedSpace (Q[i]) →
          OriginalLeviFullCompactData (EK := EK i) (D[i]) (B[i]) (K[i])
            (rotProj i) (T i).toRepresentation (η i)) ∧
        (∀ i, (∃ s : H i →* Q[i], Continuous s ∧ (D[i]).proj.comp s = MonoidHom.id (H i)) →
          (factorTest i ↔ SphericalPrincipalSeriesUnitarizable (F := F i) (B[i]) (K[i])
            (m i) (ℓH i) (r i) (νV.comp (d i).toLinearMap))) ∧
        (let P₀ := normalizedPrincipalSeries (Chart E_L) B̃L K̃L m₀ ℓ₀ δ₀ r₀ νV
        let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
        IsUnitarizableDistinguishedConstituent (L := Tangent E_L L̃) P₀.toRepresentation
          (normalizedPrincipalSeriesLieAction (Chart E_L) B̃L K̃L m₀ ℓ₀ δ₀ r₀ νV) κ₀ ↔
        (∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, factorTest i)

end

end Langlands.RealCoveringGroups
