import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactHaarInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactOrthogonalSplit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicHermitianForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HalfModularCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint

/-! # Preservation of unitarizability by normalized compact induction -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance parabolicCompactUnitaryRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance (priority := 25) parabolicCompactUnitaryModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance (priority := 25) parabolicCompactUnitaryScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance parabolicCompactUnitaryTangentFiniteDimensional {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable {G EG K EK P EP L EL R C V : Type*}
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
  [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [MeasurableMul K]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
  [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
  [Group P] [TopologicalSpace P] [T2Space P] [IsTopologicalGroup P]
  [LocallyCompactSpace P] [SecondCountableTopology P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP P] [LieGroup (Chart EP) ∞ P]
  [Group L] [TopologicalSpace L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [ChartedSpace EL L] [LieGroup (Chart EL) ∞ L]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [Group C]

section Hermitian

variable [AddCommGroup V] [Module ℂ V]

local notation "𝔤" => GroupLieAlgebra (Chart EG) G
local notation "𝔨" => GroupLieAlgebra (Chart EK) K
local notation "𝔭" => GroupLieAlgebra (Chart EP) P
local notation "𝔩" => GroupLieAlgebra (Chart EL) L

variable (a : P →* G) (ha : ContMDiff (Chart EP) (Chart EG) ∞ a)
  (u : K →* G) (hu : ContMDiff (Chart EK) (Chart EG) ∞ u)
  (i : C →* K) (ρ : Representation ℂ C V)
  (p : P →* L) (hp : ContMDiff (Chart EP) (Chart EL) ∞ p)

local notation "da" => LieGroups.homLieHom a ha
local notation "du" => LieGroups.homLieHom u hu
local notation "T" => smoothLocallyFinitePart (Chart EK) (coind i ρ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
omit [T2Space P] [IsTopologicalGroup P] [LocallyCompactSpace P]
  [SecondCountableTopology P] [FiniteDimensional ℝ EP] in
/-- The orthogonal decomposition for the compact Lie algebra gives an invariant
Haar pairing between two actions satisfying the mixed inducing trace identity.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariantHaarPairing_parabolicCompact_of_mixed
    (hai : Function.Injective da) (hui : Function.Injective du)
    (hspan : (da).toLinearMap.range ⊔ (du).toLinearMap.range = ⊤)
    (hGt : ∀ X, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 X) = 0)
    (B : LinearMap.BilinForm ℝ 𝔨) (hBsymm : B.IsSymm)
    (hBpos : ∀ X ≠ 0, 0 < B X X)
    (hBinv : ∀ X Y Z : 𝔨, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆)
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (D₁ D₂ : 𝔭 → Module.End ℂ V)
    (hD : ∀ (Y : 𝔭) (v w : V), b (D₁ Y v) w + b v (D₂ Y w) =
      (LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y) : ℂ) * b v w) :
    let _ : AddCommGroup (T).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) (T).toSubmodule
    ∀ (A₁ A₂ : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
    (_hCov₁ : ∀ k X v, (T).toRepresentation k (A₁ X v) =
      A₁ (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
    (_hCov₂ : ∀ k X v, (T).toRepresentation k (A₂ X v) =
      A₂ (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
    (_hK₁ : ∀ Z : 𝔨, A₁ (1 ⊗ₜ[ℝ] du Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
        (I := Chart EK) (coind i ρ)) Z)
    (_hK₂ : ∀ Z : 𝔨, A₂ (1 ⊗ₜ[ℝ] du Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
        (I := Chart EK) (coind i ρ)) Z)
    (_hP₁ : ∀ (Y : 𝔭) (v : (T).toSubmodule),
      (A₁ (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = D₁ Y (v.val.val 1))
    (_hP₂ : ∀ (Y : 𝔭) (v : (T).toSubmodule),
      (A₂ (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = D₂ Y (v.val.val 1)),
    ∃ H : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
      H.IsSymm ∧ (∀ k v w, H ((T).toRepresentation k v) ((T).toRepresentation k w) = H v w) ∧
      ∀ X v w, H (realLieAction A₁ X v) w + H v (realLieAction A₂ X w) = 0 := by
  intro _ A₁ A₂ hCov₁ hCov₂ hK₁ hK₂ hP₁ hP₂
  let Q := (da).range
  let e : 𝔭 ≃ₗ⁅ℝ⁆ Q := LieEquiv.ofInjective da hai
  have he (Y : Q) : da (e.symm Y) = (Y : 𝔤) :=
    congrArg Subtype.val (e.apply_symm_apply Y)
  have hBn : B.Nondegenerate := hBsymm.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun X hX ↦ by
      by_contra hn
      exact (ne_of_gt (hBpos X hn)) (hX X))
  have hKt (X : 𝔨) : LinearMap.trace ℝ 𝔨 (LieAlgebra.ad ℝ 𝔨 X) = 0 :=
    trace_eq_zero_of_bilinForm_skew B hBn (LieAlgebra.ad ℝ 𝔨 X) (hBinv X)
  let N := (Q.comap du).toSubmodule
  let W := B.orthogonal N
  obtain ⟨rP, rW, rN, sW, hG, hKsplit, hPsplit, hW, hN⟩ :=
    exists_parabolicCompactSplittings_of_invariant_form Q du hui hspan B hBsymm hBpos hBinv
  let iN : N →ₗ[ℝ] 𝔨 := N.subtype
  let iW : W →ₗ[ℝ] 𝔨 := W.subtype
  have hN' (Z : W) : rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW Z)).comp iN) = 0 := by
    change rN.comp ((LieAlgebra.ad ℝ 𝔨 (Z : 𝔨)).comp N.subtype) = 0
    exact hN Z
  let dQ (D : 𝔭 → Module.End ℂ V) (Y : Q) := D (e.symm Y)
  have hdQ (Y : Q) (v w : V) :
      b (dQ D₁ Y v) w + b v (dQ D₂ Y w) =
        (LinearMap.trace ℝ Q (LieAlgebra.ad ℝ Q Y) : ℂ) * b v w := by
    have h := hD (e.symm Y) v w
    rw [← LieAlgebra.conj_ad_apply e.symm, LinearMap.trace_conj'] at h
    exact h
  have hEval (D : 𝔭 → Module.End ℂ V)
      (A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
      (hCov : ∀ k X v, (T).toRepresentation k (A X v) =
        A (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
      (hK : ∀ Z : 𝔨, A (1 ⊗ₜ[ℝ] du Z) =
        smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Chart EK) (coind i ρ)) Z)
      (hP : ∀ (Y : 𝔭) (v : (T).toSubmodule),
        (A (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = D Y (v.val.val 1))
      (X : 𝔤) (v : (T).toSubmodule) (k : K) :
      let Y := LieGroups.lieAdjoint (I := Chart EG) (u k) X
      (A (1 ⊗ₜ[ℝ] X) v).val.val k = dQ D (rP Y) (v.val.val k) +
        (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Chart EK) (coind i ρ)) (iW (rW Y)) ((T).toRepresentation k v)).val.val 1 := by
    intro Y
    have hY : (rP Y : 𝔤) + du (iW (rW Y)) = Y := DFunLike.congr_fun hG Y
    have hX : complexifiedGroupAdjoint (I := Chart EG) u k (1 ⊗ₜ[ℝ] X) =
        (1 ⊗ₜ[ℝ] da (e.symm (rP Y))) + (1 ⊗ₜ[ℝ] du (iW (rW Y))) := by
      rw [complexifiedGroupAdjoint_tmul, ← TensorProduct.tmul_add, he, hY]
    let π := (T).toRepresentation
    have hev (f : (T).toSubmodule) : (π k f).val.val 1 = f.val.val k := by
      change f.val.val (1 * k) = f.val.val k
      rw [one_mul]
    calc
      _ = (π k (A (1 ⊗ₜ[ℝ] X) v)).val.val 1 := (hev _).symm
      _ = (A (complexifiedGroupAdjoint (I := Chart EG) u k (1 ⊗ₜ[ℝ] X))
          (π k v)).val.val 1 :=
        congrArg (fun f : (T).toSubmodule ↦ f.val.val 1) (hCov k (1 ⊗ₜ[ℝ] X) v)
      _ = _ := by
        rw [hX, map_add, LinearMap.add_apply]
        change (A (1 ⊗ₜ[ℝ] da (e.symm (rP Y))) (π k v)).val.val 1 +
          (A (1 ⊗ₜ[ℝ] du (iW (rW Y))) (π k v)).val.val 1 = _
        rw [hP, hK, hev]
  let A₀ (A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
      (X : 𝔤) (v : (T).toSubmodule) := A (1 ⊗ₜ[ℝ] X) v
  let bW := Module.finBasis ℝ W
  obtain ⟨H, hH, hsym, hHk, hHL⟩ :=
    exists_invariant_compactInductionHaarHermitianForm_of_mixed_adjoint_split
      (IG := Chart EG) (IK := Chart EK) (N := ↥N) (W := ↥W) u hu
      μ r hr hri Q iN iW rP rW rN sW bW hG hKsplit hPsplit hW hGt hKt hN'
      (dQ D₁) (dQ D₂) b hb hdQ i ρ (A₀ A₁) (A₀ A₂)
      (hEval D₁ A₁ hCov₁ hK₁ hP₁) (hEval D₂ A₂ hCov₂ hK₂ hP₂)
  refine ⟨H, hH, hsym, hHk, ?_⟩
  intro X v w
  simp only [realLieAction_apply]
  exact hHL X v w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The Haar integral defines an invariant Hermitian form when the
inducing Lie action preserves the specified Hermitian form, the compact tangent
image is Cartan-fixed, and the parabolic has the half-modular trace identity.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariantHaarHermitianForm_normalizedParabolicCompact_of_cartanInvolution
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    [LieAlgebra.IsKilling ℝ 𝔤]
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hai : Function.Injective da) (hui : Function.Injective du)
    (hfix : ∀ X, θ (du X) = du X)
    (hspan : (da).toLinearMap.range ⊔ (du).toLinearMap.range = ⊤)
    (htrace : ∀ Y : 𝔭,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := Chart EP)) Y).re =
        LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y))
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hσ : ∀ (Y : 𝔩) (v w : V),
      b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0) :
    let δ := normalizedParabolicInducingLieAction p hp halfModularCharacter
      (contMDiff_halfModularCharacter (I := Chart EP)) σ
    let _ : AddCommGroup (T).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) (T).toSubmodule
    ∀ (A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
    (_hCov : ∀ k X v, (T).toRepresentation k (A X v) =
      A (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
    (_hK : ∀ Z : 𝔨, A (1 ⊗ₜ[ℝ] du Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
        (I := Chart EK) (coind i ρ)) Z)
    (_hP : ∀ (Y : 𝔭) (v : (T).toSubmodule),
      (A (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1)),
    ∃ B : (T).toSubmodule →ₗ⋆[ℂ] (T).toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, B v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
      IsInvariantHermitianForm (T).toRepresentation (realLieAction A) B := by
  intro δ _ A hCov hK hP
  obtain ⟨hGt, _, B, hBsymm, hBpos, hBinv⟩ :=
    exists_cartanFixed_invariant_form_and_adjoint_traces θ hθ du hui hfix
  let D (Y : 𝔭) := δ (1 ⊗ₜ[ℝ] Y)
  have hD (Y : 𝔭) (v w : V) : b (D Y v) w + b v (D Y w) =
      (LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y) : ℂ) * b v w := by
    have h := normalizedParabolicInducingLieAction_sesquilinear_add p hp halfModularCharacter
      (contMDiff_halfModularCharacter (I := Chart EP)) σ b hσ Y v w
    rw [htrace] at h
    exact h
  obtain ⟨H, hH, hsym, hHK, hHL⟩ := exists_invariantHaarPairing_parabolicCompact_of_mixed
    a ha u hu i ρ hai hui hspan hGt B hBsymm hBpos hBinv μ r hr hri b hb D D hD
    A A hCov hCov hK hK hP hP
  exact ⟨H, hH, hsym, hHK, hHL⟩

end Hermitian

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

local notation "𝔤" => GroupLieAlgebra (Chart EG) G
local notation "𝔨" => GroupLieAlgebra (Chart EK) K
local notation "𝔭" => GroupLieAlgebra (Chart EP) P
local notation "𝔩" => GroupLieAlgebra (Chart EL) L

variable (a : P →* G) (ha : ContMDiff (Chart EP) (Chart EG) ∞ a)
  (u : K →* G) (hu : ContMDiff (Chart EK) (Chart EG) ∞ u)
  (i : C →* K) (ρ : Representation ℂ C V)
  (p : P →* L) (hp : ContMDiff (Chart EP) (Chart EL) ∞ p)

local notation "da" => LieGroups.homLieHom a ha
local notation "du" => LieGroups.homLieHom u hu
local notation "T" => smoothLocallyFinitePart (Chart EK) (coind i ρ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The normalized compactly realized action is unitarizable when the
inducing Lie action preserves a positive definite form, the compact tangent
image is Cartan-fixed, and the parabolic has the half-modular trace identity.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem isUnitarizable_normalizedParabolicCompact_of_cartanInvolution
    (σ : (ℂ ⊗[ℝ] 𝔩) →ₗ⁅ℂ⁆ Module.End ℂ V)
    [LieAlgebra.IsKilling ℝ 𝔤]
    (θ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hθ : IsCartanInvolution θ)
    (hai : Function.Injective da) (hui : Function.Injective du)
    (hfix : ∀ X, θ (du X) = du X)
    (hspan : (da).toLinearMap.range ⊔ (du).toLinearMap.range = ⊤)
    (htrace : ∀ Y : 𝔭,
      2 * (scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
        (contMDiff_halfModularCharacter (I := Chart EP)) Y).re =
        LinearMap.trace ℝ 𝔭 (LieAlgebra.ad ℝ 𝔭 Y))
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (hσ : ∀ (Y : 𝔩) (v w : V),
      inner ℂ (σ (1 ⊗ₜ[ℝ] Y) v) w + inner ℂ v (σ (1 ⊗ₜ[ℝ] Y) w) = 0) :
    let δ := normalizedParabolicInducingLieAction p hp halfModularCharacter
      (contMDiff_halfModularCharacter (I := Chart EP)) σ
    let _ : AddCommGroup (T).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) (T).toSubmodule
    ∀ (A : (ℂ ⊗[ℝ] 𝔤) →ₗ⁅ℂ⁆ Module.End ℂ (T).toSubmodule)
    (_hCov : ∀ k X v, (T).toRepresentation k (A X v) =
      A (complexifiedGroupAdjoint (I := Chart EG) u k X) ((T).toRepresentation k v))
    (_hK : ∀ Z : 𝔨, A (1 ⊗ₜ[ℝ] du Z) =
      smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
        (I := Chart EK) (coind i ρ)) Z)
    (_hP : ∀ (Y : 𝔭) (v : (T).toSubmodule),
      (A (1 ⊗ₜ[ℝ] da Y) v).val.val 1 = δ (1 ⊗ₜ[ℝ] Y) (v.val.val 1)),
    IsUnitarizable (T).toRepresentation (realLieAction A) := by
  intro δ _ A hCov hK hP
  let Q := (da).range
  let e : 𝔭 ≃ₗ⁅ℝ⁆ Q := LieEquiv.ofInjective da hai
  have he (Y : Q) : da (e.symm Y) = (Y : 𝔤) :=
    congrArg Subtype.val (e.apply_symm_apply Y)
  obtain ⟨hGt, hKt, B, hBsymm, hBpos, hBinv⟩ :=
    exists_cartanFixed_invariant_form_and_adjoint_traces θ hθ du hui hfix
  let N := (Q.comap du).toSubmodule
  let W := B.orthogonal N
  obtain ⟨rP, rW, rN, sW, hG, hKsplit, hPsplit, hW, hN⟩ :=
    exists_parabolicCompactSplittings_of_invariant_form Q du hui hspan B hBsymm hBpos hBinv
  let iN : N →ₗ[ℝ] 𝔨 := N.subtype
  let iW : W →ₗ[ℝ] 𝔨 := W.subtype
  have hN' (Z : W) : rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW Z)).comp iN) = 0 := by
    change rN.comp ((LieAlgebra.ad ℝ 𝔨 (Z : 𝔨)).comp N.subtype) = 0
    exact hN Z
  let dQ (Y : Q) := δ (1 ⊗ₜ[ℝ] e.symm Y)
  have hdQ (Y : Q) (v w : V) :
      inner ℂ (dQ Y v) w + inner ℂ v (dQ Y w) =
        (LinearMap.trace ℝ Q (LieAlgebra.ad ℝ Q Y) : ℂ) * inner ℂ v w := by
    have h := normalizedParabolicInducingLieAction_inner_add p hp halfModularCharacter
      (contMDiff_halfModularCharacter (I := Chart EP)) σ hσ (e.symm Y) v w
    rw [htrace, ← LieAlgebra.conj_ad_apply e.symm, LinearMap.trace_conj'] at h
    exact h
  have hEval (X : 𝔤) (v : (T).toSubmodule) (k : K) :
      let Y := LieGroups.lieAdjoint (I := Chart EG) (u k) X
      (A (1 ⊗ₜ[ℝ] X) v).val.val k = dQ (rP Y) (v.val.val k) +
        (smoothLocallyFiniteDifferential (isSmoothLocallyFinite_smoothLocallyFinitePart
          (I := Chart EK) (coind i ρ)) (iW (rW Y)) ((T).toRepresentation k v)).val.val 1 := by
    intro Y
    have hY : (rP Y : 𝔤) + du (iW (rW Y)) = Y := DFunLike.congr_fun hG Y
    have hX : complexifiedGroupAdjoint (I := Chart EG) u k (1 ⊗ₜ[ℝ] X) =
        (1 ⊗ₜ[ℝ] da (e.symm (rP Y))) + (1 ⊗ₜ[ℝ] du (iW (rW Y))) := by
      rw [complexifiedGroupAdjoint_tmul, ← TensorProduct.tmul_add, he, hY]
    let π := (T).toRepresentation
    have hev (f : (T).toSubmodule) : (π k f).val.val 1 = f.val.val k := by
      change f.val.val (1 * k) = f.val.val k
      rw [one_mul]
    calc
      _ = (π k (A (1 ⊗ₜ[ℝ] X) v)).val.val 1 := (hev _).symm
      _ = (A (complexifiedGroupAdjoint (I := Chart EG) u k (1 ⊗ₜ[ℝ] X))
          (π k v)).val.val 1 :=
        congrArg (fun f : (T).toSubmodule ↦ f.val.val 1) (hCov k (1 ⊗ₜ[ℝ] X) v)
      _ = _ := by
        rw [hX, map_add, LinearMap.add_apply]
        change (A (1 ⊗ₜ[ℝ] da (e.symm (rP Y))) (π k v)).val.val 1 +
          (A (1 ⊗ₜ[ℝ] du (iW (rW Y))) (π k v)).val.val 1 = _
        rw [hP, hK, hev]
  let A₀ (X : 𝔤) (v : (T).toSubmodule) := A (1 ⊗ₜ[ℝ] X) v
  let bW := Module.finBasis ℝ W
  unfold IsUnitarizable
  with_reducible
    have hHaar := exists_invariant_compactInductionHaarPairing_of_adjoint_split
      (IG := Chart EG) (IK := Chart EK) (N := ↥N) (W := ↥W) u hu
      μ r hr hri Q iN iW rP rW rN sW bW hG hKsplit hPsplit hW hGt hKt hN' dQ hdQ i ρ A₀
    obtain ⟨H, _, hHk, hHL⟩ := hHaar hEval
    refine ⟨H, hHk, ?_⟩
    intro X v w
    rw [realLieAction_apply]
    exact hHL X v w

end Langlands.RealCoveringGroups

