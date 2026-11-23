import LanglandsLean.RepresentationTheory.RealCoveringGroups.ChosenConstituentUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticPrincipalSeriesBound
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaMetaplecticUnitarity

/-! # Theorem 14.2 for the original metaplectic principal series

The compact groups and Lie algebras are those of the prescribed symplectic
double covers. The distinguished classes used in the theta comparison are
the chosen constituents of their existing normalized principal series.
The Section 8 reduction and the original intertwiner comparisons retain
the form in which they occur in Lemma 14.8.
-/

noncomputable section

set_option Elab.async false

open RootPairing TauCeti Matrix Module RealCoveringGroup Representation MeasureTheory
open scoped Manifold ContDiff TensorProduct ComplexOrder Topology

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] principalSeriesLieGroup

private local instance (priority := 100) metaplecticOriginalModule
    (V : Type) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance (priority := 100) metaplecticOriginalScalarTower
    (V : Type) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- A prescribed symplectic double cover with the subgroups and character
of its normalized pseudospherical principal series. -/
structure MetaplecticPrincipalSeriesRealization (n : ℕ) where
  E : Type
  F : Type
  [group : Group E]
  [topology : TopologicalSpace E]
  [modelGroup : NormedAddCommGroup F]
  [modelSpace : NormedSpace ℝ F]
  [modelComplete : CompleteSpace F]
  [modelFinite : FiniteDimensional ℝ F]
  [chart : ChartedSpace F E]
  [lieGroup : LieGroup 𝓘(ℝ, F) ∞ E]
  connected : 0 < n → ConnectedSpace E
  cover : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin n) ℝ) E
  covering : IsCoveringMap cover.proj
  B : Subgroup (Matrix.symplecticGroup (Fin n) ℝ)
  K : Subgroup (Matrix.symplecticGroup (Fin n) ℝ)
  S : Subgroup (Matrix.symplecticGroup (Fin n) ℝ)
  m : cover.preimage B →* ↥(cover.preimage S ⊓ cover.preimage K)
  logA : cover.preimage B →* Multiplicative (Fin n → ℝ)
  roots : Finset ((Fin n → ℝ) →ₗ[ℝ] ℝ)
  δ : Representation ℂ ↥(cover.preimage S ⊓ cover.preimage K) ℂ
  genuine : (preimageCover cover (S ⊓ K)).IsGenuine δ
  μ : Representation ℂ (cover.preimage K) ℂ

namespace MetaplecticPrincipalSeriesRealization

attribute [instance 100] group topology modelGroup modelSpace modelComplete modelFinite chart lieGroup

variable {n : ℕ} (D : MetaplecticPrincipalSeriesRealization n)

abbrev compactGroup := D.cover.preimage D.K

abbrev lieAlgebra := GroupLieAlgebra 𝓘(ℝ, D.F) D.E

abbrev series (ν : (Fin n → ℝ) →ₗ[ℝ] ℂ) :=
  normalizedPrincipalSeries 𝓘(ℝ, D.F) (D.cover.preimage D.B) D.compactGroup
    D.m D.logA D.δ D.roots ν

private local instance seriesAdd (ν : (Fin n → ℝ) →ₗ[ℝ] ℂ) :
    AddCommGroup (D.series ν).toSubmodule := Submodule.addCommGroup (R := ℂ) _

abbrev lieAction (ν : (Fin n → ℝ) →ₗ[ℝ] ℂ) :=
  normalizedPrincipalSeriesLieAction 𝓘(ℝ, D.F) (D.cover.preimage D.B) D.compactGroup
    D.m D.logA D.δ D.roots ν

abbrev IsUnitarizable (ν : (Fin n → ℝ) →ₗ[ℝ] ℂ) :=
  IsUnitarizableDistinguishedConstituent (D.series ν).toRepresentation (D.lieAction ν) D.μ

abbrev HasDistinguishedConstituent (ν : (Fin n → ℝ) →ₗ[ℝ] ℂ) :=
  HasDistinguishedJointTypeSubquotient D.μ (D.series ν).toRepresentation (D.lieAction ν)

abbrev multiplicity {V : Type} [AddCommGroup V] [Module ℂ V]
    (μ : Representation ℂ D.compactGroup V) :=
  CompactMultiplicity (D.cover.preimage D.S) D.compactGroup D.δ μ

end MetaplecticPrincipalSeriesRealization

attribute [local instance] MetaplecticPrincipalSeriesRealization.seriesAdd

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local notation "bB[" P "," E "," h "]" => (exists_typeB_simple_coroot_pairings P E h).choose

/-- The reflection multiplicity and the original simple and long
intertwiners used for the real metaplectic factor in Lemma 14.8. -/
structure MetaplecticPetiteIntertwiners {r : ℕ}
    (D : MetaplecticPrincipalSeriesRealization (r + 1)) where
  ι : Type
  [finiteRoots : Fintype ι]
  V : Type
  [additiveV : AddCommGroup V]
  [complexV : Module ℂ V]
  [finiteV : FiniteDimensional ℂ V]
  μ : Representation ℂ D.compactGroup V
  [finiteMultiplicity : FiniteDimensional ℂ (D.multiplicity μ)]
  P : RootPairing ι ℝ (Dual ℝ (Fin (r + 1) → ℝ)) (Fin (r + 1) → ℝ)
  [rootSystem : P.IsRootSystem]
  [crystallographic : P.IsCrystallographic]
  [reduced : P.IsReduced]
  [dualReduced : P.flip.IsReduced]
  eRoot : Basis (Fin (r + 1)) ℝ (Dual ℝ (Fin (r + 1) → ℝ))
  heB : Set.range P.root = Langlands.RootData.rootSetB eRoot
  EK : Type
  HK : Type
  [normedEK : NormedAddCommGroup EK]
  [realEK : NormedSpace ℝ EK]
  [topologyHK : TopologicalSpace HK]
  IK : ModelWithCorners ℝ EK HK
  [chartK : ChartedSpace HK D.compactGroup]
  σ : Representation ℂ P.weylGroup (D.multiplicity μ)
  e : (ℂ ⊗[ℝ] (Dual ℝ (Fin (r + 1) → ℝ))) ≃ₗ[ℂ] D.multiplicity μ
  h12_5 : ∀ w v, e ((P.weylGroupRootRep w).baseChange ℂ v) = σ w (e v)
  [measurableK : MeasurableSpace D.compactGroup]
  u : Basis (Fin (Module.finrank ℂ V)) ℂ V
  dk : MeasureTheory.Measure D.compactGroup
  E : ∀ ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ,
    μ.IntertwiningMap (D.series ν).toRepresentation ≃ₗ[ℂ] D.multiplicity μ
  hE : ∀ ν F v, E ν F v = (F v).val.val (1 : D.E)
  c : InnerProductSpace.Core ℂ (D.multiplicity μ)
  hc : ∀ f g, c.inner f g =
    ∑ j, ∫ t, inner ℂ (f (μ t (u j))) (g (μ t (u j))) ∂dk
  w₀ : P.weylGroup
  hw₀ : ∀ i, (bB[P,eRoot,heB]).IsPos i →
    ¬ (bB[P,eRoot,heB]).IsPos (P.weylGroupToPerm w₀ i)
  hδres : D.δ = D.μ.comp (Subgroup.inclusion
    (inf_le_right : D.cover.preimage D.S ⊓ D.compactGroup ≤ D.compactGroup))
  hμ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ V) μ
  hμ₀ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ ℂ) D.μ
  rot : (bB[P,eRoot,heB]).support → ℝ → D.compactGroup
  hrot : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot i)
  hrot₀ : ∀ i, rot i 0 = 1
  hadd : ∀ i s t, rot i (s + t) = rot i s * rot i t
  h4 : ∀ i, rot i (4 * Real.pi) = 1
  hπ : ∀ i, (rot i Real.pi : D.E) ∈ D.cover.preimage D.S
  hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance μ hμ
    (rootCompactGenerator (I := IK) (rot i) (hrot₀ i))).HasEigenvalue z → ‖z‖ ≤ 2
  hlevel₀ : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance D.μ hμ₀
    (rootCompactGenerator (I := IK) (rot i) (hrot₀ i))).HasEigenvalue z → ‖z‖ ≤ 1 / 2
  κ : (bB[P,eRoot,heB]).support → ℝ
  hTwo : ∀ i, (κ i = 0 ∧ rot i (2 * Real.pi) = 1) ∨
    (κ i = 1 / 2 ∧ ∀ w : ℂ, D.μ (rot i (2 * Real.pi)) w = -w)
  n : (bB[P,eRoot,heB]).support →
    ↥(D.compactGroup ⊓ Subgroup.normalizer (D.cover.preimage D.S))
  hn : ∀ i, Subgroup.inclusion
    (inf_le_left : D.compactGroup ⊓ Subgroup.normalizer (D.cover.preimage D.S) ≤
      D.compactGroup) (n i) = rot i (Real.pi / 2)
  hσ : ∀ (i : (bB[P,eRoot,heB]).support) φ v, (σ (RootPairing.weylGroup.ofIdx P i) φ) v =
    D.μ (rot i (Real.pi / 2)) (φ (μ (rot i (-(Real.pi / 2))) v))
  S : (bB[P,eRoot,heB]).support → ℂ → Module.End ℂ (D.multiplicity μ)
  hmer : ∀ i φ v, MeromorphicOn (fun z ↦ (S i z φ) v) Set.univ
  hreal : ∀ i (s : ℝ), 0 < s → ∀ φ v, (S i (s : ℂ) φ) v =
    rankOneMultiplicityIntegral (rot i) μ D.μ (κ i) s φ.toLinearMap v
  hordinary : ∀ i (z : ℂ), 1 + z / ((1 - κ i : ℝ) : ℂ) ≠ 0 →
    ∀ φ v, (S i z φ) v = toMeromorphicNFAt (fun t ↦ (S i t φ) v) z z
  T : (Dual ℝ (Fin (r + 1) → ℝ)) → Module.End ℂ (D.multiplicity μ)
  h13_12 : ∀ (uL lL : List (bB[P,eRoot,heB]).support),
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
          ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ)))).prod
  h13_10 : ∀ (ν : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ), (∀ H, (ν H).im = 0) →
    (∀ β : (bB[P,eRoot,heB]).support,
      0 ≤ P.toLinearMap (Complex.reLm.comp ν) (P.coroot β)) →
    (D.IsUnitarizable ν →
      w₀ • (Complex.reLm.comp ν) = -(Complex.reLm.comp ν) ∧
        ∀ v, 0 ≤ c.inner v (T (Complex.reLm.comp ν) v)) ∧
    (w₀ • (Complex.reLm.comp ν) = -(Complex.reLm.comp ν) →
      ∃ (B : (D.series ν).toSubmodule →ₗ⋆[ℂ] (D.series ν).toSubmodule →ₗ[ℂ] ℂ)
        (L : (D.series ν).toRepresentation.IntertwiningMap (D.series (-ν)).toRepresentation),
        IsInvariantHermitianForm (L := D.lieAlgebra) (V := (D.series ν).toSubmodule)
          (D.series ν).toRepresentation (realLieAction (D.lieAction ν)) B ∧
        (∀ v w, B v w = ∫ t, inner ℂ (v.val.val (t : D.E)) ((L w).val.val (t : D.E)) ∂dk) ∧
        T (Complex.reLm.comp ν) = (E (-ν)).toLinearMap.comp
          ((IntertwiningMap.llcomp μ (D.series ν).toRepresentation
            (D.series (-ν)).toRepresentation L).comp (E ν).symm.toLinearMap))

namespace MetaplecticPrincipalSeriesRealization

/-- The parameter linear functional with the prescribed coordinates. -/
def parameter {n : ℕ} (ν : Fin n → ℂ) : (Fin n → ℝ) →ₗ[ℝ] ℂ :=
  (Pi.basisFun ℝ (Fin n)).constr ℝ ν

theorem parameter_single {n : ℕ} (ν : Fin n → ℂ) (i : Fin n) :
    parameter ν (Pi.single i 1) = ν i := by
  rw [← Pi.basisFun_apply ℝ, parameter, Module.Basis.constr_basis]

/-- The isomorphism class of the chosen distinguished constituent. -/
def constituentClass {n : ℕ} (D : MetaplecticPrincipalSeriesRealization n)
    (ν : Fin n → ℂ) (hJ : D.HasDistinguishedConstituent (parameter ν)) :
    JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} D.compactGroup (ℂ ⊗[ℝ] D.lieAlgebra) ↦ True) :=
  Quotient.mk _ ⟨distinguishedJointRepresentation hJ, True.intro⟩

theorem isUnitarizableClass_iff {n : ℕ} (D : MetaplecticPrincipalSeriesRealization n)
    (ν : Fin n → ℂ) (hJ : D.HasDistinguishedConstituent (parameter ν)) :
    JointRepresentation.IsUnitarizableClass (D.constituentClass ν hJ) ↔
      D.IsUnitarizable (parameter ν) := by
  change (distinguishedJointRepresentation hJ).IsUnitarizable ↔ _
  exact (isUnitarizableDistinguishedConstituent_iff_chosen (L := D.lieAlgebra)
    (V := (D.series (parameter ν)).toSubmodule) D.μ
    (D.series (parameter ν)).toRepresentation (D.lieAction (parameter ν)) hJ).symm

abbrev constituentClasses (D : ∀ n, MetaplecticPrincipalSeriesRealization n)
    (hJ : ∀ n ν, (D n).HasDistinguishedConstituent (parameter ν))
    (n : ℕ) (ν : Fin n → ℂ) :=
  (D n).constituentClass ν (hJ n ν)

end MetaplecticPrincipalSeriesRealization

section MetaplecticFamily

open MetaplecticPrincipalSeriesRealization (constituentClasses parameter parameter_single)

variable (D : ∀ n, MetaplecticPrincipalSeriesRealization n)
  (I : ∀ r, MetaplecticPetiteIntertwiners (D (r + 1)))
  (hJ : ∀ n ν, (D n).HasDistinguishedConstituent (parameter ν))

local notation "U" => JointRepresentation.IsUnitarizableClass

variable
  (h8 : ∀ (r s : ℕ) (x : Fin (r + 1) → ℝ) (z : Fin s → ℂ),
    (∀ i, (z i).im ≠ 0) →
    (D (r + 1 + s)).IsUnitarizable (parameter (Fin.append (fun i ↦ (x i : ℂ)) z)) →
    ∃ q : (Fin (r + 1) → ℝ) →ₗ[ℝ] ℂ, (∀ H, (q H).im = 0) ∧
      (∀ i, (I r).eRoot.equivFun (Complex.reLm.comp q) i = x i) ∧
      (D (r + 1)).IsUnitarizable q)

include h8 in
set_option linter.style.haveILetI false in
/-- Lemma 14.8 on the distinguished classes of the original normalized
metaplectic principal series. The real factor is supplied by the
Section 8 reduction. -/
theorem h148 (r s : ℕ) (x : Fin (r + 1) → ℝ) (z : Fin s → ℂ)
    (horder : ∀ i : Fin r, x i.succ ≤ x i.castSucc) (hnonneg : 0 ≤ x (Fin.last r))
    (hz : ∀ i, (z i).im ≠ 0)
    (hu : U (constituentClasses D hJ (r + 1 + s) (Fin.append (fun i ↦ (x i : ℂ)) z))) :
    x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ) := by
  let D₀ := D (r + 1 + s)
  let D₁ := D (r + 1)
  let J := I r
  letI := D₀.connected (by omega)
  letI := D₁.connected (by omega)
  letI := J.finiteRoots
  letI := J.additiveV
  letI := J.complexV
  letI := J.finiteV
  letI := J.finiteMultiplicity
  letI := J.rootSystem
  letI := J.crystallographic
  letI := J.reduced
  letI := J.dualReduced
  letI := J.normedEK
  letI := J.realEK
  letI := J.topologyHK
  letI := J.chartK
  letI := J.measurableK
  let ν := Fin.append (fun i ↦ (x i : ℂ)) z
  have hunit := (D₀.isUnitarizableClass_iff ν (hJ (r + 1 + s) ν)).mp hu
  exact lemma148_original_first_real_coordinate_le
    (ι := J.ι) (E₀ := D₀.E) (E₁ := D₁.E) (F₀ := D₀.F) (F₁ := D₁.F) (V₁ := J.V)
    (r := r) (s₀ := s) D₀.cover D₁.cover
    D₀.covering D₁.covering D₀.B D₀.K D₀.S D₁.B D₁.K D₁.S
    D₀.m D₁.m D₀.logA D₁.logA D₀.roots D₁.roots D₀.δ D₁.δ D₀.genuine D₁.genuine
    D₀.μ D₁.μ J.μ J.P J.eRoot J.heB J.IK J.σ J.e J.h12_5 J.u J.dk J.E J.hE J.c J.hc
    J.w₀ J.hw₀ J.hδres J.hμ J.hμ₀ J.rot J.hrot J.hrot₀ J.hadd J.h4 J.hπ J.hlevel J.hlevel₀
    J.κ J.hTwo J.n J.hn J.hσ J.S J.hmer J.hreal J.hordinary J.T J.h13_12 J.h13_10
    (parameter ν) x z (parameter_single ν) hz horder hnonneg
    (fun _ hz' hu' ↦ h8 r s x z hz' hu') hunit

variable (hJM : ∀ n ν lam, SignedCoordinateEquivalent ν lam →
  constituentClasses D hJ n ν = constituentClasses D hJ n lam)

include h8 hJM in
/-- Fact 0(b), obtained from Lemma 14.8 by signed normalization of the
ordered real block. -/
theorem metaplectic_fact0b (n : ℕ) (ν : Fin n → ℂ) (hu : U (constituentClasses D hJ n ν)) :
    ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (n : ℝ) - 1 / 2 := by
  have hW (l : ℕ) (lam η : Fin l → ℂ) (heq : SignedCoordinateEquivalent lam η)
      (hU : U (constituentClasses D hJ l lam)) : U (constituentClasses D hJ l η) := by
    rw [← hJM l lam η heq]
    exact hU
  exact real_coordinate_bound_of_signed_ordered_blocks
    (fun n ν ↦ U (constituentClasses D hJ n ν)) hW (h148 D I hJ h8) n ν hu

variable (KO LO : ℕ → Type*)
  [∀ n, Group (KO n)] [∀ n, LieRing (LO n)] [∀ n, LieAlgebra ℝ (LO n)]
  (JO : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n) ↦ True))
  (lowRank : ∀ N, JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KO N) (ℂ ⊗[ℝ] LO N) ↦ True) → Prop)
  (thetaLift : ∀ l N, JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (D l).compactGroup (ℂ ⊗[ℝ] (D l).lieAlgebra) ↦ True) →
    JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KO N) (ℂ ⊗[ℝ] LO N) ↦ True) → Prop)

variable
  (h1 : ∀ n m (ν : Fin n → ℂ), n ≤ m →
    (U (JO (n + m) (Fin.append ν (rhoCoordinates m))) ↔ U (JO n ν)))
  (h2 : ∀ n m (ν : Fin n → ℂ), n + 2 ≤ m →
    lowRank (n + m) (JO (n + m) (Fin.append ν (rhoCoordinates m))))
  (hinduction : ∀ n m (ν : Fin n → ℂ),
    thetaLift n (n + m) (constituentClasses D hJ n ν) (JO (n + m) (Fin.append ν (rhoCoordinates m))))
  (hstable : ∀ n m
    (τ : JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (D n).compactGroup (ℂ ⊗[ℝ] (D n).lieAlgebra) ↦ True))
    (π : JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KO (n + m)) (ℂ ⊗[ℝ] LO (n + m)) ↦ True)),
    n ≤ m → thetaLift n (n + m) τ π → U τ → U π)
  (hLi_harmonics : ∀ N (α : Fin N → ℂ),
    lowRank N (JO N α) → U (JO N α) →
    ∃ l, 2 * l ≤ N ∧ ∃ lam : Fin l → ℂ,
      U (constituentClasses D hJ l lam) ∧ thetaLift l N (constituentClasses D hJ l lam) (JO N α))
  (hPrzebinda : ∀ l N (lam : Fin l → ℂ) (α : Fin N → ℂ),
    2 * l ≤ N → thetaLift l N (constituentClasses D hJ l lam) (JO N α) →
    coordinateSquares lam + coordinateSquares (rhoCoordinates (N - l)) = coordinateSquares α)

include h8 hJM h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The pointwise unitarity equivalence of Theorem 14.2 for the original
metaplectic principal series, using the proved Fact 0(b).

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
theorem theorem142_original_unitarizable (n : ℕ) (ν : Fin n → ℂ) :
    U (JO n ν) ↔ U (constituentClasses D hJ n ν) :=
  @theorem142_unitarizable_of_metaplectic_bound
    KO (fun n ↦ ↥(D n).compactGroup) LO (fun n ↦ (D n).lieAlgebra)
    inferInstance (fun _ ↦ inferInstance) inferInstance inferInstance
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) JO (constituentClasses D hJ) hJM
    lowRank thetaLift (metaplectic_fact0b D I hJ h8 hJM)
    h1 h2 hinduction hstable hLi_harmonics hPrzebinda n ν

include h8 hJM h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The same-rank theta bijection of Theorem 14.2 for the original
metaplectic principal series, using the proved Fact 0(b).

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
theorem theorem142_original (n : ℕ)
    (theta : Set.range (JO n) → Set.range (constituentClasses D hJ n))
    (h14_1 : ∀ ν, (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val = constituentClasses D hJ n ν)
    (h14_1_inj : Function.Injective theta) :
    Set.BijOn theta {π | U π.val} {τ | U τ.val} :=
  @theorem142_of_metaplectic_bound
    KO (fun n ↦ ↥(D n).compactGroup) LO (fun n ↦ (D n).lieAlgebra)
    inferInstance (fun _ ↦ inferInstance) inferInstance inferInstance
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) JO (constituentClasses D hJ) hJM
    lowRank thetaLift
    (metaplectic_fact0b D I hJ h8 hJM)
    h1 h2 hinduction hstable hLi_harmonics hPrzebinda n theta h14_1 h14_1_inj

end MetaplecticFamily

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.h148
#print axioms Langlands.RealCoveringGroups.metaplectic_fact0b
#print axioms Langlands.RealCoveringGroups.theorem142_original_unitarizable
#print axioms Langlands.RealCoveringGroups.theorem142_original
