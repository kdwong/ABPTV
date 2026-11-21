import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFullFactorUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorRotationData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorCoverComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRootConjugation
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Projection

/-! # The covering-side Levi equivalence with prescribed simple factors -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule Langlands.RootData
open RealCoveringGroup Representation
open scoped Classical ContDiff DirectSum Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "Tangent" E:arg G:arg => GroupLieAlgebra (Chart E) G
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The Cartan is the direct sum of the central Cartan and the Cartans
of the retained simple components. Its simple coordinates are the
same maps as those used to restrict the inducing parameter.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryLevi_cartan_equiv_of_simpleCoroots
    {L V ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [AddCommGroup V] [Module ℝ V] [decIndex : DecidableEq ι]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (Δ : (rootSystem a).Base) (ν : a →ₗ[ℝ] ℂ)
    (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.1)).im)
    (c : a ≃ₗ[ℝ] V)
    {A I : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
    (b : ∀ i, Module.Basis (I i) ℝ (A i))
    (r : (Σ i, I i) ≃ {α : Δ.support // (ν (coroot α.val.val)).im = 0})
    (d : ∀ i, A i →ₗ[ℝ] V)
    (hd : ∀ i j, d i (b i j) = c (coroot (r ⟨i, j⟩).val.val.val)) :
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    ∃ e : (Z × (⨁ i, A i)) ≃ₗ[ℝ] V,
      ∀ (z : Z) (x : ⨁ i, A i), e (z, x) = (z : V) + DirectSum.toModule ℝ ι V d x := by
  classical
  intro Z
  let v (j : Σ i, I i) : a := coroot (r j).val.val.val
  have hv : LinearIndependent ℝ v := by
    have hr : Function.Injective (fun j : Σ i, I i ↦ (r j).val) :=
      Subtype.val_injective.comp r.injective
    have hvDef : (⇑Δ.toCoweightBasis ∘ fun j : Σ i, I i ↦ (r j).val) = v := by
      funext j
      exact Δ.toCoweightBasis_apply (r j).val
    rw [← hvDef]
    exact Δ.toCoweightBasis.linearIndependent.comp (fun j ↦ (r j).val) hr
  have hspan : Submodule.span ℝ (Set.range v) = imaginaryLeviCorootSpan a ν := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨(r j).val.val, (r j).property⟩, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨α, rfl⟩
      have hα := (coroot_mem_span_vanishing_simple_iff Δ ν hdom α.val).mpr α.property
      apply (Submodule.span_le.mpr ?_) hα
      rintro _ ⟨β, hβ, rfl⟩
      obtain ⟨j, hj⟩ := r.surjective ⟨⟨β, hβ.1⟩, hβ.2⟩
      refine Submodule.subset_span ⟨j, ?_⟩
      exact congrArg (fun x : {α : Δ.support // (ν (coroot α.val.val)).im = 0} ↦
        coroot x.val.val.val) hj
  let b' := DFinsupp.basis b
  let q := DirectSum.toModule ℝ ι V d
  have hq : q = b'.constr ℝ (c ∘ v) := by
    apply b'.ext
    intro j
    have hb' : b' j = DirectSum.lof ℝ ι A j.1 (b j.1 j.2) := by
      apply b'.repr.injective
      rw [b'.repr_self]
      let e : ((Σ i, I i) →₀ ℝ) ≃ (Π₀ i, I i →₀ ℝ) := sigmaFinsuppEquivDFinsupp
      apply e.injective
      simp [e, b', DFinsupp.basis, DirectSum.lof]
      change DFinsupp.single j.1 (Finsupp.single j.2 (1 : ℝ)) =
        DFinsupp.mapRange (fun i (x : A i) ↦ (b i).repr x) (fun i ↦ map_zero (b i).repr)
          (DFinsupp.single j.1 (b j.1 j.2))
      rw [DFinsupp.mapRange_single, (b j.1).repr_self]
    rw [b'.constr_basis, hb']
    exact (DirectSum.toModule_lof (R := ℝ) (φ := d) j.1 (b j.1 j.2)).trans (hd j.1 j.2)
  have hqinj : Function.Injective q := by
    rw [hq]
    exact b'.injective_constr_of_linearIndependent (hv.map' c.toLinearMap (LinearEquiv.ker c))
  have hqrange : q.range = (imaginaryLeviCorootSpan a ν).map c.toLinearMap := by
    rw [hq, b'.constr_range, Set.range_comp]
    change Submodule.span ℝ (c.toLinearMap '' Set.range v) =
      (imaginaryLeviCorootSpan a ν).map c.toLinearMap
    rw [← Submodule.map_span c.toLinearMap (Set.range v), hspan]
  have hcompl : IsCompl Z q.range := by
    rw [hqrange]
    exact ((Submodule.orderIsoMapComap c).isCompl_iff).mp
      (isCompl_imaginaryLeviCorootSpan_imaginaryLeviCenterCartan a ν).symm
  refine ⟨((LinearEquiv.refl ℝ Z).prodCongr (LinearEquiv.ofInjective q hqinj)).trans
    (Submodule.prodEquivOfIsCompl Z q.range hcompl), ?_⟩
  intro z x
  rfl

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

set_option backward.isDefEq.respectTransparency false in
set_option backward.inferInstanceAs.wrap false in
set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- The covering-side equivalence for the imaginary-parameter Levi,
with the original normalized inducing data on the prescribed simple
groups. The central factor is constructed in the ambient Cartan.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_equation82b_of_simpleFactors
    {E E_B E_I E_L J_L W_L E_K E_T V U EndA : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [FiniteDimensional ℝ E_B] [CompleteSpace E_B]
    [NormedAddCommGroup E_I] [NormedSpace ℝ E_I] [FiniteDimensional ℝ E_I] [CompleteSpace E_I]
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [NormedAddCommGroup J_L] [NormedSpace ℝ J_L] [FiniteDimensional ℝ J_L] [CompleteSpace J_L]
    [NormedAddCommGroup W_L] [NormedSpace ℝ W_L] [FiniteDimensional ℝ W_L]
    [NormedAddCommGroup E_K] [NormedSpace ℝ E_K] [FiniteDimensional ℝ E_K]
    [NormedAddCommGroup E_T] [NormedSpace ℝ E_T] [CompleteSpace E_T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G] [IsKilling ℝ (Tangent E G)] [IsSimple ℝ (Tangent E G)]
    [ChartedSpace E_B B] [LieGroup (Chart E_B) ∞ B]
    [ChartedSpace E_L L] [LieGroup (Chart E_L) ∞ L] [HasCentralRadical ℝ (Tangent E_L L)]
    [ChartedSpace E_I ↥(B ⊓ L)] [LieGroup (Chart E_I) ∞ ↥(B ⊓ L)]
    [ChartedSpace J_L BL] [LieGroup (Chart J_L) ∞ BL]
    [ChartedSpace W_L KL] [LieGroup (Chart W_L) ∞ KL] [CompactSpace KL] [Finite ↥(BL ⊓ KL)]
    [ChartedSpace E_K (C.preimage K)] [LieGroup (Chart E_K) ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
    [ChartedSpace E_T (borelThetaIntersection θ B)] [LieGroup (Chart E_T) ∞ (borelThetaIntersection θ B)]
    (hC : IsTopologicalDoubleCover C) (hM : B ⊓ K ≤ L)
    (a : LieSubalgebra ℝ (Tangent E G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent E G)]
    (c : a ≃ₗ[ℝ] V) (ν : a →ₗ[ℝ] ℂ)
    (Y : a) (hY : ∀ α : a.root, α.1 Y ≠ 0)
    (hθ : ContMDiff (Chart E) (Chart E) ∞ θ)
    (hθi : ContMDiff (Chart E) (Chart E) ∞ θ.symm)
    (hθa : ∀ x : a, homLieDifferential (I := Chart E) (J := Chart E) θ.toMonoidHom
      (x : Tangent E G) = -(x : Tangent E G))
    (hA : ContMDiff (Chart E_T) (Chart E) ∞ (borelThetaIntersection θ B).subtype)
    (hAr : (homLieHom (borelThetaIntersection θ B).subtype hA).toLinearMap.range = a.toSubmodule)
    (hAcomm : ∀ (x y : borelThetaIntersection θ B), Commute (x : G) (y : G))
    (hB : ContMDiff (Chart E_B) (Chart E) ∞ B.subtype)
    (hL : ContMDiff (Chart E_L) (Chart E) ∞ L.subtype)
    (hI : ContMDiff (Chart E_I) (Chart E) ∞ (B ⊓ L).subtype)
    (hdi : Function.Injective (homLieHom L.subtype hL))
    (hLrange : (homLieHom L.subtype hL).toLinearMap.range =
      (imaginaryParameterCentralizer a ν).toSubmodule)
    (hBi : Function.Injective (homLieHom B.subtype hB))
    (hBrange : (homLieHom B.subtype hB).toLinearMap.range = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1 Y}, (rootSpace a α.1.1).toSubmodule)
    (pos : Multiplicative V →* G) (hposi : Function.Injective pos)
    (hpos : ∀ v : V, pos (Multiplicative.ofAdd v) = lieGroupExp (I := Chart E) (c.symm v : Tangent E G))
    (ρ : G →* EndAˣ) (hρ : ContMDiff (Chart E) (Chart EndA) ∞ ρ)
    (hρi : Function.Injective ρ) (hρd : Function.Injective (homLieHom ρ hρ))
    (ℓ : B →* Multiplicative V) (hℓ : ContMDiff (Chart E_B) (Chart V) ∞ (fun b ↦ (ℓ b).toAdd))
    (hBLog : ∀ (x : Tangent E_B B) (hx : homLieHom B.subtype hB x ∈ a),
      mfderiv (Chart E_B) (Chart V) (fun b ↦ (ℓ b).toAdd) 1 x = c ⟨homLieHom B.subtype hB x, hx⟩)
    (hML : BL ⊓ KL = Subgroup.centralizer
      (exponentialSubgroup (M := Chart E_L) (a.comap (homLieHom L.subtype hL)).toSubmodule : Set L) ⊓ KL)
    (hBS : ∀ x : L, ∃ b : BL, ∃ s : Subgroup.connectedComponentOfOne L, (b : L) * (s : L) = x)
    (m_L : BL →* ↥(BL ⊓ KL))
    [hscKernel : SimplyConnectedSpace m_L.ker] [hlpcKernel : LocallyPathConnectedSpace m_L.ker]
    (hm_L : Continuous m_L) (hret_L : ∀ z, m_L (Subgroup.inclusion inf_le_left z) = z)
    (b_L : L → BL) (k_L : L → KL)
    (hb_L : ContMDiff (Chart E_L) (Chart J_L) ∞ b_L)
    (hk_L : ContMDiff (Chart E_L) (Chart W_L) ∞ k_L)
    (hBK_L : ∀ x : L, (b_L x : L) * (k_L x : L) = x ∧ m_L (b_L x) = 1)
    {F J W A : ι → Type}
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, ConnectedSpace (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)] [∀ i, FiniteDimensional ℝ (J i)]
    [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [∀ i, IsKilling ℝ (Tangent (F i) (H i))] [∀ i, IsSimple ℝ (Tangent (F i) (H i))]
    (B_H Ksrc : ∀ i, Subgroup (H i))
    [∀ i, ChartedSpace (J i) (B_H i)] [∀ i, LieGroup (Chart (J i)) ∞ (B_H i)]
    [∀ i, ChartedSpace (W i) (Ksrc i)] [∀ i, LieGroup (Chart (W i)) ∞ (Ksrc i)]
    [∀ i, CompactSpace (Ksrc i)] [∀ i, Finite ↥(B_H i ⊓ Ksrc i)]
    [∀ i, Finite (u i).ker]
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (Tangent E_L L) 1) // IsAtom I})
    (hu : ∀ i, ContMDiff (Chart (F i)) (Chart E_L) ∞ (u i))
    (hui : ∀ i, Function.Injective (homLieHom (u i) (hu i)))
    (huRange : ∀ i, (homLieHom (u i) (hu i)).toLinearMap.range =
      (j i).val.toSubmodule.map (derivedSeries ℝ (Tangent E_L L) 1).incl.toLinearMap)
    (aH : ∀ i, LieSubalgebra ℝ (Tangent (F i) (H i)))
    [∀ i, (aH i).IsCartanSubalgebra] [∀ i, IsTriangularizable ℝ (aH i) (Tangent (F i) (H i))]
    (cH : ∀ i, aH i ≃ₗ[ℝ] A i) (YH : ∀ i, aH i)
    (hBH : ∀ i, ContMDiff (Chart (J i)) (Chart (F i)) ∞ (B_H i).subtype)
    (hBHi : ∀ i, Function.Injective (homLieHom (B_H i).subtype (hBH i)))
    (hBHr : ∀ i, (homLieHom (B_H i).subtype (hBH i)).toLinearMap.range = (aH i).toSubmodule ⊔
      ⨆ α : {α : (aH i).root // 0 < α.1 (YH i)}, (rootSpace (aH i) α.1.1).toSubmodule)
    (hfin_H : ∀ i, Finite (Subgroup.center (H i)))
    (hcent_H : ∀ i, Subgroup.center (H i) ≤ Ksrc i)
    (hM_H : ∀ i, B_H i ⊓ Ksrc i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (aH i).toSubmodule : Set (H i)) ⊓ Ksrc i)
    (hsq : ∀ i (x : ↥(B_H i ⊓ Ksrc i)), x ^ 2 = 1)
    (m : ∀ i, B_H i →* ↥(B_H i ⊓ Ksrc i))
    [∀ i, SimplyConnectedSpace (m i).ker] [∀ i, LocallyPathConnectedSpace (m i).ker]
    (hm : ∀ i, Continuous (m i)) (hret : ∀ i z, m i (Subgroup.inclusion inf_le_left z) = z)
    (bH : ∀ i, H i → B_H i) (kH : ∀ i, H i → Ksrc i)
    (hbH : ∀ i, ContMDiff (Chart (F i)) (Chart (J i)) ∞ (bH i))
    (hkH : ∀ i, ContMDiff (Chart (F i)) (Chart (W i)) ∞ (kH i))
    (hBK : ∀ i (x : H i), (bH i x : H i) * (kH i x : H i) = x ∧ m i (bH i x) = 1)
    (ℓH : ∀ i, B_H i →* Multiplicative (A i)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (hℓH : ∀ i, ContMDiff (Chart (J i)) (Chart (A i)) ∞ (fun b ↦ (ℓH i b).toAdd))
    (hBHLog : ∀ i (x : Tangent (J i) (B_H i)) (hx : homLieHom (B_H i).subtype (hBH i) x ∈ aH i),
      mfderiv (Chart (J i)) (Chart (A i)) (fun b ↦ (ℓH i b).toAdd) 1 x =
        cH i ⟨homLieHom (B_H i).subtype (hBH i) x, hx⟩)
    (hsurj_H : ∀ i, Function.Surjective
      (mfderiv (Chart (J i)) (Chart (A i)) (fun b ↦ (ℓH i b).toAdd) 1))
    (htrace_H : ∀ i (x : Tangent (J i) (B_H i)), (∑ α ∈ r i, α)
      (mfderiv (Chart (J i)) (Chart (A i)) (fun b ↦ (ℓH i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x))
    (ΔH : ∀ i, (rootSystem (aH i)).Base)
    (p : a.root → SL →* G) (q : ∀ i, (aH i).root → SL →* H i)
    (Δ : (rootSystem a).Base) (hdom : ∀ α ∈ Δ.support, 0 ≤ (ν (coroot α.1)).im)
    (rootMap : ∀ i, (ΔH i).support → a.root)
    (rootIndex : (Σ i, (ΔH i).support) ≃ {α : Δ.support // (ν (coroot α.val.val)).im = 0})
    (hrootIndex : ∀ i α, (rootIndex ⟨i, α⟩).val.val = rootMap i α)
    (hpair : ∀ i (α β : (ΔH i).support), (rootSystem (aH i)).pairingIn ℤ α β =
      (rootSystem a).pairingIn ℤ (rootMap i α) (rootMap i β))
    (hSL₂ : ∀ i (α : (ΔH i).support), (f i).comp (q i α) = p (rootMap i α))
    (hq : ∀ i α, ContMDiff IS (Chart (F i)) ∞ (q i α))
    (hqH : ∀ i (α : (ΔH i).support),
      homLieDifferential (I := IS) (J := Chart (F i)) (q i α) (sl2TangentLieEquiv.symm sl2H) =
        ((rootSystem (aH i)).coroot α : Tangent (F i) (H i)))
    (φ : a.root → sl →ₗ⁅ℝ⁆ Tangent E G)
    (hp : ∀ α, ContMDiff IS (Chart E) ∞ (p α))
    (hdp : ∀ α (v : Tangent (ℝ × ℝ × ℝ) SL),
      homLieDifferential (I := IS) (J := Chart E) (p α) v = φ α (sl2TangentLieEquiv v))
    {X_H T_H K_H : ι → Type}
    [∀ i, Group (X_H i)] [∀ i, TopologicalSpace (X_H i)] [∀ i, IsTopologicalGroup (X_H i)]
    [∀ i, T2Space (X_H i)] [∀ i, ConnectedSpace (X_H i)]
    [∀ i, NormedAddCommGroup (T_H i)] [∀ i, NormedSpace ℝ (T_H i)] [∀ i, CompleteSpace (T_H i)]
    [∀ i, NormedAddCommGroup (K_H i)] [∀ i, NormedSpace ℝ (K_H i)] [∀ i, FiniteDimensional ℝ (K_H i)]
    (C_H : ∀ i, AlgebraicDoubleCover (H i) (X_H i))
    (hC_H : ∀ i, IsTopologicalDoubleCover (C_H i))
    (hambient : let P := rootSystem a
      let form := P.posRootForm ℤ
      ∀ α, let loop := rankOneRotationLoop (p α) (hp α).continuous
        hC.liftPath loop 1 (loop.source.trans C.proj.map_one.symm) 1 = 1 ↔
          ¬ (P.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α))
    (hsource : ∀ i, let P := rootSystem (aH i)
      let form := P.posRootForm ℤ
      ∀ {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y] [ConnectedSpace Y]
        (D' : AlgebraicDoubleCover (H i) Y) (hD' : IsCoveringMap (D'.proj : Y → H i)),
        (∃ α, P.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α) ∧ ∀ α,
          let loop := rankOneRotationLoop (q i α) (hq i α).continuous
          hD'.liftPath loop 1 (loop.source.trans D'.proj.map_one.symm) 1 = 1 ↔
            ¬ (P.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength α))
    (θ_H : ∀ i, MulAut (H i)) (hK_H : ∀ i, Ksrc i = cartanFixedSubgroup (θ_H i))
    (hθ_H : ∀ i, ContMDiff (Chart (F i)) (Chart (F i)) ∞ (θ_H i))
    (hθi_H : ∀ i, ContMDiff (Chart (F i)) (Chart (F i)) ∞ (θ_H i).symm)
    [∀ i, ChartedSpace (T_H i) (borelThetaIntersection (θ_H i) (B_H i))]
    [∀ i, LieGroup (Chart (T_H i)) ∞ (borelThetaIntersection (θ_H i) (B_H i))]
    [∀ i, ChartedSpace (K_H i) ((C_H i).preimage (cartanFixedSubgroup (θ_H i)))]
    [∀ i, LieGroup (Chart (K_H i)) ∞ ((C_H i).preimage (cartanFixedSubgroup (θ_H i)))]
    [∀ i, CompactSpace ((C_H i).preimage (cartanFixedSubgroup (θ_H i)))]
    [∀ i, ConnectedSpace ((C_H i).preimage (cartanFixedSubgroup (θ_H i)))]
    (hKProj_H : ∀ i, ContMDiff (Chart (K_H i)) (Chart (F i)) ∞
      ((C_H i).proj.comp ((C_H i).preimage (cartanFixedSubgroup (θ_H i))).subtype))
    (hneg_H : ∀ i (x : aH i), mulAutDifferential (θ_H i) (hθ_H i) (hθi_H i)
      (x : Tangent (F i) (H i)) = -(x : Tangent (F i) (H i)))
    (φ_H : ∀ i, (aH i).root → sl →ₗ⁅ℝ⁆ Tangent (F i) (H i))
    (ξ_H : ∀ i, (aH i).root → ℝ → (C_H i).preimage (cartanFixedSubgroup (θ_H i)))
    (hR_H : ∀ i, IsNormalizedRootFamily (IG := Chart (F i)) (IK := Chart (K_H i))
      (IA := Chart (T_H i)) (C_H i) (B_H i) (cartanFixedSubgroup (θ_H i))
      (compactCartanIntersection (θ_H i) (B_H i)) (θ_H i) (hθ_H i) (hθi_H i) (aH i) (φ_H i) (ξ_H i))
    (hGenM_H : ∀ i, Subgroup.closure (Set.range (prescribedRootElements (hR_H i))) = ⊤)
    (hdq : ∀ i α (v : Tangent (ℝ × ℝ × ℝ) SL),
      homLieDifferential (I := IS) (J := Chart (F i)) (q i α) v = φ_H i α (sl2TangentLieEquiv v))
    {EndH : ι → Type}
    [∀ i, NormedRing (EndH i)] [∀ i, NormedAlgebra ℝ (EndH i)] [∀ i, CompleteSpace (EndH i)]
    (ρ_H : ∀ i, H i →* (EndH i)ˣ)
    (hρ_H : ∀ i, ContMDiff (Chart (F i)) (Chart (EndH i)) ∞ (ρ_H i))
    (hρi_H : ∀ i, Function.Injective (ρ_H i))
    (ξ : a.root → ℝ → C.preimage K)
    (hR : IsNormalizedRootFamily (IG := Chart E) (IK := Chart E_K) (IA := Chart E_T)
      C B K (compactCartanIntersection θ B) θ hθ hθi a φ ξ)
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
      IsSmoothFiniteRepresentation (I := Chart E_K) inferInstance κ)
    (hgenκ : (preimageCover C K).IsGenuine κ)
    (hirrκ : IsIrreducible (κ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype))
    (hκlevel : letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ
        (compactRootVectors hR) (1 / 2))
    (hκend : ∀ α, ¬ Module.End.HasEigenvalue (κ (ξ α Real.pi)) (-1))
    (eB : B_H = fun i ↦ B[i]) (eK : Ksrc = fun i ↦ K[i])
    (hlift : ∀ i (x : C.preimage (B ⊓ K)), ∃ v : H i ≃ₜ* H i, ∀ y,
      f i (v y) = C.proj (x : X) * f i y * (C.proj (x : X))⁻¹) :
    let Z := (imaginaryLeviCenterCartan a ν).map c.toLinearMap
    let νV := ν.comp c.symm.toLinearMap
    let r₀ := (Finset.univ.filter (fun α : a.root ↦
      0 < α.1 Y ∧ (ν (coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let m' : ∀ i, B[i] →* ↥(B[i] ⊓ K[i]) :=
      cast (congrArg₂ (fun S T : ∀ i, Subgroup (H i) ↦ ∀ i, S i →* ↥(S i ⊓ T i)) eB eK) m
    let ℓ' : ∀ i, B[i] →* Multiplicative (A i) :=
      cast (congrArg (fun S : ∀ i, Subgroup (H i) ↦ ∀ i, S i →* Multiplicative (A i)) eB) ℓH
    ∃ d : ∀ i, A i →L[ℝ] V,
    (∀ i, Function.Injective (d i)) ∧
    (∀ i (α : (ΔH i).support), d i (cH i ((rootSystem (aH i)).coroot α)) =
      c (coroot (rootMap i α).1)) ∧
    (∀ i (b : B[i]), d i (ℓ' i b).toAdd = (ℓ ((f i).subgroupComap B b)).toAdd) ∧
    (∃ e : (Z × (⨁ i, A i)) ≃ₗ[ℝ] V,
      ∀ (z : Z) (x : ⨁ i, A i), e (z, x) = (z : V) +
        DirectSum.toModule ℝ ι V (fun i ↦ (d i).toLinearMap) x) ∧
    (∀ i, OriginalLeviFactorCoverCases C (C_H i) (f i)
      (∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
        ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
          ((rootSystem a).posRootForm ℤ).rootLength (rootMap i α))) ∧
    OriginalLeviEquation82b C B L θ u (E_L := E_L) (F := F) hC
      (fun i ↦ (hL.comp (hu i)).continuous)
      m_L m' ℓ ℓ' r₀ r νV Z d κ (EK := W)
      (fun i α t ↦ q i α (sl2Rotation t)) := by
  classical
  subst B_H
  subst Ksrc
  intro Z νV r₀ m'₀ ℓ'₀
  let : HasCentralRadical ℝ (Tangent E G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hneg : ∀ x : a, mulAutDifferential θ hθ hθi (x : Tangent E G) = -(x : Tangent E G) := hθa
  have hφN (α : a.root) := (hR.2.2.2.2.2 α).1
  have hξN (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace _ _ (hφN α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    cartan_root_hom_F_mem_rootSpace a (mulAutDifferential θ hθ hθi) hneg α (φ α)
      (hφN α).2.2.2.1 (hφN α).2.2.2.2.2
  have hcξ (α : a.root) : Continuous (ξ α) := (hξN α).1.continuous
  have hξ₀ (α : a.root) : ξ α 0 = 1 := (hξN α).2.1
  have hξmul (α : a.root) (s t : ℝ) : ξ α (s + t) = ξ α s * ξ α t := (hξN α).2.2.1 s t
  have hξneg (α : a.root) (t : ℝ) : ξ α (-t) = (ξ α t)⁻¹ := by
    have he : ξ α (-t) * ξ α t = 1 := by rw [← hξmul, neg_add_cancel, hξ₀]
    calc
      ξ α (-t) = (ξ α (-t) * ξ α t) * (ξ α t)⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = (ξ α t)⁻¹ := by rw [he, one_mul]
  have hξproj (α : a.root) (t : ℝ) : C.proj (ξ α t) = p α (sl2Rotation t) :=
    congrFun ((hξN α).project_eq_map_sl2Rotation (hφN α).1 (p α) (hp α) (hdp α)) t
  have hquarter (α β : a.root) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      ξ β (Real.pi / 2) * ξ α t * (ξ β (Real.pi / 2))⁻¹ = ξ ((rootSystem a).reflectionPerm β α) (ε * t) := by
    obtain ⟨ε, he⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR p hp hdp hC hneg ρ hρ hρi α β
    cases ε
    · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa only [Bool.false_eq_true, if_false, neg_one_mul] using he t⟩
    · exact ⟨1, Or.inl rfl, fun t ↦ by simpa only [if_true, one_mul] using he t⟩
  have hξconj (x : C.preimage (B ⊓ K)) (α : a.root) :
      (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ α t) * C.proj (x : X) = C.proj (ξ α t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ α t) * C.proj (x : X) = C.proj (ξ α (-t))) := by
    let m : C.preimage K := ⟨(x : X), x.property.2⟩
    let y := C.proj (x : X)
    have hAy : y ∈ borelThetaIntersection θ B := by
      have hx : y ∈ compactCartanIntersection θ B := (compactCartanIntersection_eq θ B).symm ▸ x.property
      exact hx.1
    have h := original_compact_rootRotation_signed_projected_conjugation (Chart E) (Chart E_T)
      (Chart E_K) a (C.proj.comp (C.preimage K).subtype) (borelThetaIntersection θ B).subtype
      hA hAr θ hθ hθi hneg α (φ α) (hφN α) (ξ α) (hξN α) m m.property
      (fun z ↦ hAcomm ⟨y, hAy⟩ z)
    have hconj {v w : G} (hv : v * y = y * w) : y⁻¹ * v * y = w := by
      calc
        y⁻¹ * v * y = y⁻¹ * (v * y) := mul_assoc _ _ _
        _ = y⁻¹ * (y * w) := congrArg (y⁻¹ * ·) hv
        _ = w := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact h.imp (fun h t ↦ hconj (h t)) (fun h t ↦ hconj (h t))
  let dL := homLieHom L.subtype hL
  have hf (i : ι) : ContMDiff (Chart (F i)) (Chart E) ∞ (f i) := hL.comp (hu i)
  let sBase (i : ι) : (ΔH i).support ↪ Δ.support :=
    ⟨fun α ↦ (rootIndex ⟨i, α⟩).val, fun α β h ↦ by
      have he := rootIndex.injective (Subtype.ext h)
      exact (Sigma.mk.inj_iff.mp he).2.eq⟩
  have hsBase (i : ι) (α β : (ΔH i).support) :
      (rootSystem (aH i)).pairingIn ℤ α β = (rootSystem a).pairingIn ℤ (sBase i α) (sBase i β) := by
    have hα : (sBase i α).val = rootMap i α := hrootIndex i α
    have hβ : (sBase i β).val = rootMap i β := hrootIndex i β
    rw [hα, hβ]
    exact hpair i α β
  let covered (i : ι) := let P := rootSystem a
    let form := P.posRootForm ℤ
    ∃ α : (ΔH i).support, P.IsG2 ∨ ∀ β, form.rootLength β ≤ form.rootLength (sBase i α)
  have hclass (i : ι) := by
    let : LocallyPathConnectedSpace (H i) := ChartedSpace.locallyPathConnectedSpace (F i) (H i)
    let : PathConnectedSpace (H i) := PathConnectedSpace.of_locallyPathConnectedSpace
    let : Nonempty (aH i).root := ⟨(hsource i (C_H i) (hC_H i)).1.choose⟩
    exact leviFactor_doubleCover_classification (rootSystem a) (rootSystem (aH i)) Δ (ΔH i)
      (sBase i) (hsBase i) ((rootSystem a).posRootForm ℤ) ((rootSystem (aH i)).posRootForm ℤ)
      C (C_H i) (f i) hC (hf i).continuous (hC_H i) (q i) (fun α ↦ (hq i α).continuous)
      p (fun α ↦ (hp α).continuous)
      (fun α ↦ by simpa only [sBase, Function.Embedding.coeFn_mk, hrootIndex] using hSL₂ i α)
      hambient (fun D' hD' ↦ hsource i D' hD')
  have hcases (i : ι) : OriginalLeviFactorCoverCases C (C_H i) (f i)
      (∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
        ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
          ((rootSystem a).posRootForm ℤ).rootLength (rootMap i α)) := by
    have hc : covered i ↔ ∃ α : (ΔH i).support, (rootSystem a).IsG2 ∨
        ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
          ((rootSystem a).posRootForm ℤ).rootLength (rootMap i α) := by
      simp only [covered, sBase, Function.Embedding.coeFn_mk, hrootIndex]
    exact ⟨fun hn ↦ (hclass i).2.2 (fun h ↦ hn (hc.mp h)),
      fun hy ↦ ((hclass i).2.1 (hc.mpr hy)).1⟩
  have hRot (i : ι) := by
    have h := exists_originalLeviFactor_connectedNormalizedRotations C hC (f i) (hf i).continuous
      (C_H i) (hC_H i) (covered i) (fun h ↦ ((hclass i).2.1 h).1) (hclass i).2.2
      (B[i]) (θ_H i) (hθ_H i) (hθi_H i)
      (hKProj_H i) (aH i) (hneg_H i) (φ_H i) (ξ_H i) (hR_H i) (hGenM_H i)
      (q i) (hq i) (hdq i) (ρ_H i) (hρ_H i) (hρi_H i)
    rw [← hK_H i] at h
    exact h
  have hdf (i : ι) (x : Tangent (F i) (H i)) :
      homLieHom (f i) (hf i) x = dL (homLieHom (u i) (hu i) x) :=
    DFunLike.congr_fun (homLieDifferential_comp (u i) L.subtype (hu i) hL) x
  have hfi (i : ι) : Function.Injective (homLieHom (f i) (hf i)) := by
    intro x y hxy
    exact hui i (hdi ((hdf i x).symm.trans (hxy.trans (hdf i y))))
  have hpH (α : a.root) : homLieDifferential (I := IS) (J := Chart E) (p α)
      (sl2TangentLieEquiv.symm sl2H) = (coroot α.1 : Tangent E G) := by
    rw [hdp, sl2TangentLieEquiv.apply_symm_apply]
    exact (sl2Hom_imageTriple (φ α) (hφN α).2.1).h_eq_coroot (a.isNonZero_coe_root α) (hE α) (hF α)
  have hdData (i : ι) := by
    let : ConnectedSpace (m i).ker := inferInstance
    let : Finite (B[i] ⧸ Subgroup.connectedComponentOfOne (B[i])) :=
      finite_components_of_finite_character_connected_kernel (m i)
    exact originalLeviFactor_logarithm_coordinates_of_simple_rankOne (f i) (hf i) (hfi i)
      B hB ρ hρ hρd a (aH i) (ΔH i) (rootMap i) p (fun α ↦ q i α) hp (fun α ↦ hq i α)
      (hSL₂ i) hpH (hqH i) (YH i) c (cH i) ℓ hℓ (B[i]) le_rfl (hBH i) (hBHi i) (ℓH i) (hℓH i)
      (hBHr i) hBLog (hBHLog i)
  choose d hd hdH hcoroot hlog using hdData
  have hdecomp : ∃ e : (Z × (⨁ i, A i)) ≃ₗ[ℝ] V,
      ∀ (z : Z) (x : ⨁ i, A i), e (z, x) = (z : V) +
        DirectSum.toModule ℝ ι V (fun i ↦ (d i).toLinearMap) x :=
    imaginaryLevi_cartan_equiv_of_simpleCoroots (decIndex := decIndex) a Δ ν hdom c
      (fun i ↦ (ΔH i).toCoweightBasis.map (cH i)) rootIndex (fun i ↦ (d i).toLinearMap)
      (fun i α ↦ by
        rw [Module.Basis.map_apply, (ΔH i).toCoweightBasis_apply]
        exact (hcoroot i α).trans
          (congrArg (fun β : a.root ↦ c (coroot β.val)) (hrootIndex i α).symm))
  let aL := a.comap dL
  obtain ⟨haL, _, _⟩ := exists_cartanEquiv_imaginaryParameterLevi a ν dL hdi hLrange
  let : aL.IsCartanSubalgebra := haL
  have haLab (x : Tangent E_L L) (hx : x ∈ aL) (y : Tangent E_L L) (hy : y ∈ aL) :
      ⁅x, y⁆ = 0 := by
    apply hdi
    change dL ⁅x, y⁆ = dL 0
    rw [dL.map_lie]
    exact (congrArg (fun z : a ↦ (z : Tangent E G))
      (trivial_lie_zero a a (⟨dL x, hx⟩ : a) (⟨dL y, hy⟩ : a))).trans dL.map_zero.symm
  obtain ⟨uZ, huZ, huZi, huZd, huZRange, hBZ, hKZ, hlogZ, htraceZ⟩ :=
    exists_originalLevi_splitCentralCoordinate L B hL hB a c ν θ hθ hθa pos hposi hpos ℓ hℓ
      hdi hLrange hBi (hBrange.symm ▸ le_sup_left) hBLog
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : ChartedSpace Z (Multiplicative Z) := realVectorGroupChartedSpace Z
  let : LieGroup (Chart Z) ∞ (Multiplicative Z) := realVectorGroupLieGroup Z
  let : IsTopologicalGroup (Multiplicative Z) := topologicalGroup_of_lieGroup (Chart Z) ∞
  let BZ := B.comap (L.subtype.comp uZ)
  let KZ := (K).comap (L.subtype.comp uZ)
  have hBZ_top : BZ = ⊤ := hBZ
  have hKZ_bot : KZ = ⊥ := hKZ
  let : Fact (IsOpen (BZ : Set (Multiplicative Z))) := ⟨by rw [hBZ_top]; exact isOpen_univ⟩
  let : DiscreteTopology KZ := by rw [hKZ_bot]; infer_instance
  let cBZ : ChartedSpace Z BZ := openSubgroupChartedSpace BZ
  let lBZ : LieGroup (Chart Z) ∞ BZ := openSubgroupLieGroup (Chart Z) BZ
  let cKZ : ChartedSpace (Fin 0 → ℝ) KZ := ChartedSpace.ofDiscreteTopology
  obtain ⟨lKZ, hcompactZ, hfiniteZ, hmZ, hretZ, hbZ, hkZ, hBKZ, hℓZ, hsurjZ, htraceB_Z⟩ :=
    splitCentralVectorGroup_normalizedInducingData_of_eq Z BZ KZ hBZ hKZ htraceZ
  let mZ : BZ →* ↥(BZ ⊓ KZ) := 1
  let bZ (x : Multiplicative Z) : BZ := ⟨x, by rw [show BZ = ⊤ from hBZ]; exact Subgroup.mem_top x⟩
  let kZ (_ : Multiplicative Z) : KZ := 1
  let eBZ : BZ ≃ₜ Multiplicative Z :=
    (Homeomorph.setCongr (show (BZ : Set (Multiplicative Z)) = Set.univ from
      congrArg (fun S : Subgroup (Multiplicative Z) ↦ (S : Set (Multiplicative Z))) hBZ)).trans
      (Homeomorph.Set.univ _)
  let eKer : mZ.ker ≃ₜ Multiplicative Z :=
    ((Homeomorph.setCongr (show (mZ.ker : Set BZ) = Set.univ from
      congrArg (fun S : Subgroup BZ ↦ (S : Set BZ)) MonoidHom.ker_one)).trans
      (Homeomorph.Set.univ _)).trans eBZ
  let H' (i : Option ι) : Type := i.elim (Multiplicative Z) H
  let F' (i : Option ι) : Type := i.elim Z F
  let J' (i : Option ι) : Type := i.elim Z J
  let W' (i : Option ι) : Type := i.elim (Fin 0 → ℝ) W
  let A' (i : Option ι) : Type := i.elim Z A
  let (i : Option ι) : Group (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option ι) : TopologicalSpace (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option ι) : IsTopologicalGroup (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option ι) : T2Space (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option ι) : ConnectedSpace (H' i) := by
    cases i with
    | none => exact inferInstanceAs (ConnectedSpace Z)
    | some i => exact inferInstanceAs (ConnectedSpace (H i))
  let (i : Option ι) : NormedAddCommGroup (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : NormedSpace ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : FiniteDimensional ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : NormedAddCommGroup (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option ι) : NormedSpace ℝ (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option ι) : FiniteDimensional ℝ (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option ι) : NormedAddCommGroup (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option ι) : NormedSpace ℝ (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option ι) : FiniteDimensional ℝ (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option ι) : NormedAddCommGroup (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option ι) : NormedSpace ℝ (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option ι) : FiniteDimensional ℝ (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option ι) : CompleteSpace (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option ι) : ChartedSpace (F' i) (H' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (F' i) (H' i))
      (realVectorGroupChartedSpace Z) (fun j ↦ inferInstanceAs (ChartedSpace (F j) (H j))) i
  let (i : Option ι) : LieGroup (Chart (F' i)) ∞ (H' i) :=
    Option.rec (motive := fun i ↦ LieGroup (Chart (F' i)) ∞ (H' i))
      (realVectorGroupLieGroup Z) (fun j ↦ inferInstanceAs (LieGroup (Chart (F j)) ∞ (H j))) i
  let : SimplyConnectedSpace (Multiplicative Z) := inferInstanceAs (SimplyConnectedSpace Z)
  let : LocallyPathConnectedSpace (Multiplicative Z) := inferInstanceAs (LocallyPathConnectedSpace Z)
  let : SimplyConnectedSpace (H' none) := inferInstanceAs (SimplyConnectedSpace Z)
  let : LocallyPathConnectedSpace (H' none) := inferInstanceAs (LocallyPathConnectedSpace Z)
  let : IsAddTorsionFree Z := IsAddTorsionFree.of_isTorsionFree ℝ Z
  let : IsMulTorsionFree (H' none) := inferInstanceAs (IsMulTorsionFree (Multiplicative Z))
  let g (i : Option ι) : H' i →* L := by
    cases i with
    | none => exact uZ
    | some i => exact u i
  have hg (i : Option ι) : ContMDiff (Chart (F' i)) (Chart E_L) ∞ (g i) := by
    cases i with
    | none => exact huZ
    | some i => exact hu i
  let (i : Option ι) : Finite (g i).ker := by
    cases i with
    | none =>
      change Finite uZ.ker
      rw [MonoidHom.ker_eq_bot _ huZi]
      infer_instance
    | some i => exact inferInstanceAs (Finite (u i).ker)
  have hgi (i : Option ι) : Function.Injective (homLieHom (g i) (hg i)) := by
    cases i with
    | none => exact huZd
    | some i => exact hui i
  have hgRange (i : Option ι) : (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (LieAlgebra.center ℝ (Tangent E_L L)).toSubmodule
        (fun k ↦ (j k).val.toSubmodule.map (derivedSeries ℝ (Tangent E_L L) 1).incl.toLinearMap) := by
    cases i with
    | none => exact huZRange
    | some i => exact huRange i
  let T_Z := Tangent Z (Multiplicative Z)
  let dZ := homLieHom uZ huZ
  have hdZ_center (x : T_Z) : dZ x ∈ (center ℝ (Tangent E_L L)).toSubmodule := by
    rw [← huZRange]
    exact ⟨x, rfl⟩
  let : IsLieAbelian T_Z := ⟨fun x y ↦ by
    apply huZd
    change dZ ⁅x, y⁆ = dZ 0
    rw [dZ.map_lie]
    exact ((LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp (hdZ_center y) (dZ x)).trans dZ.map_zero.symm⟩
  let a' (i : Option ι) : LieSubalgebra ℝ (Tangent (F' i) (H' i)) :=
    Option.rec (motive := fun i ↦ LieSubalgebra ℝ (Tangent (F' i) (H' i)))
      (⊤ : LieSubalgebra ℝ T_Z) aH i
  let (i : Option ι) : (a' i).IsCartanSubalgebra := by
    cases i with
    | none => exact inferInstanceAs ((⊤ : LieSubalgebra ℝ T_Z).IsCartanSubalgebra)
    | some i => exact inferInstanceAs ((aH i).IsCartanSubalgebra)
  have ha'_L (i : Option ι) : a' i ≤ aL.comap (homLieHom (g i) (hg i)) := by
    cases i with
    | none =>
      intro x _
      change homLieHom uZ huZ x ∈ aL
      exact center_le_of_isCartanSubalgebra aL (hdZ_center x)
    | some i =>
      intro x hx
      change dL (homLieHom (u i) (hu i) x) ∈ a
      rw [← hdf i x, ← hdH i (⟨x, hx⟩ : aH i)]
      exact (c.symm (d i (cH i ⟨x, hx⟩))).property
  let B' (i : Option ι) := B.comap (L.subtype.comp (g i))
  let K' (i : Option ι) := (K).comap (L.subtype.comp (g i))
  let (i : Option ι) : ChartedSpace (J' i) (B' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (J' i) (B' i))
      cBZ (fun j ↦ inferInstanceAs (ChartedSpace (J j) (B[j]))) i
  let (i : Option ι) : ChartedSpace (W' i) (K' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (W' i) (K' i))
      cKZ (fun j ↦ inferInstanceAs (ChartedSpace (W j) (K[j]))) i
  let (i : Option ι) : LieGroup (Chart (J' i)) ∞ (B' i) :=
    Option.rec (motive := fun i ↦ LieGroup (Chart (J' i)) ∞ (B' i))
      lBZ (fun j ↦ inferInstanceAs (LieGroup (Chart (J j)) ∞ (B[j]))) i
  let (i : Option ι) : LieGroup (Chart (W' i)) ∞ (K' i) :=
    Option.rec (motive := fun i ↦ LieGroup (Chart (W' i)) ∞ (K' i))
      lKZ (fun j ↦ inferInstanceAs (LieGroup (Chart (W j)) ∞ (K[j]))) i
  let (i : Option ι) : CompactSpace (K' i) := by
    cases i with
    | none => exact hcompactZ
    | some i => exact inferInstanceAs (CompactSpace (K[i]))
  let (i : Option ι) : Finite ↥(B' i ⊓ K' i) := by
    cases i with
    | none => exact hfiniteZ
    | some i => exact inferInstanceAs (Finite ↥(B[i] ⊓ K[i]))
  let (i : Option ι) : DiscreteTopology ↥(B' i ⊓ K' i) := Finite.instDiscreteTopology
  let m' (i : Option ι) : B' i →* ↥(B' i ⊓ K' i) := by
    cases i with
    | none => exact mZ
    | some i => exact m i
  let b' (i : Option ι) : H' i → B' i := by
    cases i with
    | none => exact bZ
    | some i => exact bH i
  let k' (i : Option ι) : H' i → K' i := by
    cases i with
    | none => exact kZ
    | some i => exact kH i
  let ℓ' (i : Option ι) : B' i →* Multiplicative (A' i) := by
    cases i with
    | none => exact BZ.subtype
    | some i => exact ℓH i
  let r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ) := fun i ↦ by
    cases i with
    | none => exact ∅
    | some i => exact r i
  let d' : ∀ i, A' i →L[ℝ] V := fun i ↦ by
    cases i with
    | none => exact Z.subtypeL
    | some i => exact d i
  let I' (i : Option ι) : Type := i.elim PEmpty (fun j ↦ (aH j).root)
  let (i : ι) : Finite (I' (some i)) := inferInstanceAs (Finite (aH i).root)
  let (i : ι) : (rootSystem (aH i)).IsCrystallographic := inferInstance
  let (i : ι) : (rootSystem (aH i)).IsReduced := inferInstance
  let (i : ι) : (rootSystem (aH i)).IsRootSystem := inferInstance
  let : IsEmpty (I' none) := inferInstanceAs (IsEmpty PEmpty)
  let (i : Option ι) : SimplyConnectedSpace (m' i).ker := by
    cases i with
    | none => exact eKer.toHomotopyEquiv.simplyConnectedSpace
    | some i => exact inferInstanceAs (SimplyConnectedSpace (m i).ker)
  let (i : Option ι) : LocallyPathConnectedSpace (m' i).ker := by
    cases i with
    | none => exact eKer.isOpenEmbedding.locallyPathConnectedSpace
    | some i => exact inferInstanceAs (LocallyPathConnectedSpace (m i).ker)
  have hm' (i : Option ι) : Continuous (m' i) := by
    cases i with
    | none => exact hmZ
    | some i => exact hm i
  have hret' (i : Option ι) (z : ↥(B' i ⊓ K' i)) : m' i (Subgroup.inclusion inf_le_left z) = z := by
    cases i with
    | none => exact hretZ z
    | some i => exact hret i z
  have hb' (i : Option ι) : ContMDiff (Chart (F' i)) (Chart (J' i)) ∞ (b' i) := by
    cases i with
    | none => exact hbZ
    | some i => exact hbH i
  have hk' (i : Option ι) : ContMDiff (Chart (F' i)) (Chart (W' i)) ∞ (k' i) := by
    cases i with
    | none => exact hkZ
    | some i => exact hkH i
  have hBK' (i : Option ι) (x : H' i) : (b' i x : H' i) * (k' i x : H' i) = x ∧ m' i (b' i x) = 1 := by
    cases i with
    | none => exact hBKZ x
    | some i => exact hBK i x
  have hℓ' (i : Option ι) : ContMDiff (Chart (J' i)) (Chart (A' i)) ∞ (fun b : B' i ↦ (ℓ' i b).toAdd) := by
    cases i with
    | none => exact hℓZ
    | some i => exact hℓH i
  have hlog' (i : Option ι) (b : B' i) :
      d' i (ℓ' i b).toAdd = (ℓ ((L.subtype.comp (g i)).subgroupComap B b)).toAdd := by
    cases i with
    | none => exact (hlogZ b).symm
    | some i => exact hlog i b
  have hsurj' (i : Option ι) : Function.Surjective
      (mfderiv (Chart (J' i)) (Chart (A' i)) (fun b : B' i ↦ (ℓ' i b).toAdd) 1) := by
    cases i with
    | none => exact hsurjZ
    | some i => exact hsurj_H i
  have htrace' (i : Option ι) (x : Tangent (J' i) (B' i)) : (∑ α ∈ r' i, α)
      (mfderiv (Chart (J' i)) (Chart (A' i)) (fun b : B' i ↦ (ℓ' i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x) := by
    cases i with
    | none =>
      rw [show r' none = ∅ from rfl, Finset.sum_empty, LinearMap.zero_apply]
      exact (htraceB_Z x).symm
    | some i => exact htrace_H i x
  have hdZ : (d' none).toLinearMap.range = Z := Z.range_subtype
  let idG := MonoidHom.id G
  have hidG : ContMDiff (Chart E) (Chart E) ∞ idG := contMDiff_id
  have hidGd : Function.Injective (homLieDifferential (I := Chart E) (J := Chart E) idG) := by
    change Function.Injective (homLieDifferential (I := Chart E) (J := Chart E) (MonoidHom.id G))
    rw [homLieDifferential_id]
    exact Function.injective_id
  let : ChartedSpace J_L (B.comap L.subtype) := ‹ChartedSpace J_L BL›
  let : LieGroup (Chart J_L) ∞ (B.comap L.subtype) := ‹LieGroup (Chart J_L) ∞ BL›
  obtain ⟨hsurj_L, htrace_L⟩ := originalLeviBorel_normalization_on_comap
    B L (ED := J_L) hB hL hI idG hidG hidGd
    ρ hρ hρd a Y hY ν c ℓ hℓ (by simpa only [idG, MonoidHom.id_comp] using hBrange)
    (by simpa only [idG, MonoidHom.id_comp] using hLrange)
    (by simpa only [idG, MonoidHom.id_comp] using hBLog)
  let qB := L.subtype.subgroupComap B
  have hqB : ContMDiff (Chart J_L) (Chart E_B) ∞ qB :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom qB
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hξmem := originalLevi_projected_rotation_mem a ν L K hL hLrange C φ hE hF p hp hdp ξ hξproj
  have hretn (i : ι) (α : (ΔH i).support) :
      (νV (c ((rootSystem a).coroot (rootMap i α)))).im = 0 := by
    simpa only [νV, LinearMap.comp_apply, LinearEquiv.coe_coe, c.symm_apply_apply,
      rootSystem_coroot_apply, ← hrootIndex i α] using
      (rootIndex ⟨i, α⟩).property
  have hξmem' (α : {α : a.root // (νV (c ((rootSystem a).coroot α))).im = 0}) (t : ℝ) :
      C.proj (ξ α.val t) ∈ L :=
    hξmem ⟨α.val, by
       simpa only [νV, LinearMap.comp_apply, LinearEquiv.coe_coe, c.symm_apply_apply,
         rootSystem_coroot_apply] using α.property⟩ t
  obtain ⟨hreal, m₀, hm₀, hret₀, hproj₀, _, hT, hunit⟩ :=
    originalLevi_unitarizable_iff_splitCenter_and_full_factors C B K L g
      (E₀ := E_L) (Eᵦ := J_L) (Eₖ := W_L) (E_A := E_K)
      (E' := F') (Eᵦ' := J') (Eₖ' := W') (A := A') (I := I') hM
      (ρ.comp L.subtype) (hρ.comp hL) (hρi.comp L.subtype_injective) j hg huZi aL a' haLab ha'_L hgi hgRange
      hfin_H hcent_H hML hM_H hBS m_L hm_L hret_L b_L k_L hb_L hk_L hBK_L
      m' hm' hret' b' k' hb' hk' hBK' ℓ ℓ' r₀ r' νV d' (rootSystem a) (fun i ↦ rootSystem (aH i)) c cH
      ΔH q p rootMap hretn hcoroot hSL₂ hC hlog' hd κ hκ hgenκ hirrκ hRot
      ξ hξmem' hcξ hξ₀ hξmul hξneg hξproj hquarter hκlevel hκend hBZ hKZ rfl Z hdZ hsq hlift hξconj
      (hℓ.comp hqB) hsurj_L hℓ' hsurj' htrace_L htrace'
  exact ⟨d, hd, hcoroot, hlog, hdecomp, hcases, hreal, m₀, hm₀, hret₀, hproj₀, hT, hunit⟩

end

end Langlands.RealCoveringGroups
