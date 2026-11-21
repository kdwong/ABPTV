import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarHermitianForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAdjointDerivative
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicComplementTrace

/-! # Infinitesimal invariance of the compact Haar pairing -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance parabolicCompactHaarRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {G EG HG K EK HK B C V W N J : Type*}
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group K] [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [CompleteSpace EK] [FiniteDimensional ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
  [BoundarylessManifold IK K] [T2Space K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [MeasurableMul K]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [Group C]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [Fintype J]
  [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
  (u : K →* G) (hu : ContMDiff IK IG ∞ u)

local notation "𝔤" => GroupLieAlgebra IG G
local notation "𝔨" => GroupLieAlgebra IK K
local notation "du" => LieGroups.homLieHom u hu

section Hermitian

local instance (priority := 25) parabolicCompactHaarModuleReal
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance (priority := 25) parabolicCompactHaarScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

variable [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- For a common parabolic and compact tangent splitting, Haar integration
pairs two actions when the inducing terms together give the parabolic trace.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariant_compactInductionHaarHermitianForm_of_mixed_adjoint_split
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Bˣ) (hr : ContMDiff IG 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, B)) r))
    (P : LieSubalgebra ℝ 𝔤)
    (iN : N →ₗ[ℝ] 𝔨) (iW : W →ₗ[ℝ] 𝔨)
    (rP : 𝔤 →ₗ[ℝ] P) (rW : 𝔤 →ₗ[ℝ] W) (rN : 𝔨 →ₗ[ℝ] N) (sW : 𝔨 →ₗ[ℝ] W)
    (e : Module.Basis J ℝ W)
    (hG : P.incl.toLinearMap.comp rP + ((du).toLinearMap.comp iW).comp rW = LinearMap.id)
    (hK : iN.comp rN + iW.comp sW = LinearMap.id)
    (hP : rP.comp P.incl.toLinearMap = LinearMap.id)
    (hW : rW.comp (du).toLinearMap = sW)
    (hGtrace : ∀ X, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 X) = 0)
    (hKtrace : ∀ X, LinearMap.trace ℝ 𝔨 (LieAlgebra.ad ℝ 𝔨 X) = 0)
    (hN : ∀ Z, rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW Z)).comp iN) = 0)
    (dP₁ dP₂ : P → Module.End ℂ V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hdP : ∀ Y v w, b (dP₁ Y v) w + b v (dP₂ Y w) =
      (LinearMap.trace ℝ P (LieAlgebra.ad ℝ P Y) : ℂ) * b v w)
    (i : C →* K) (σ : Representation ℂ C V) :
    let T := smoothLocallyFinitePart IK (coind i σ)
    let π := T.toRepresentation
    let dK := smoothLocallyFiniteDifferential
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i σ))
    ∀ (A₁ A₂ : 𝔤 → T.toSubmodule → T.toSubmodule),
      (∀ X v k, let Y := LieGroups.lieAdjoint (I := IG) (u k) X
        (A₁ X v).val.val k = dP₁ (rP Y) (v.val.val k) +
          (dK (iW (rW Y)) (π k v)).val.val 1) →
      (∀ X v k, let Y := LieGroups.lieAdjoint (I := IG) (u k) X
        (A₂ X v).val.val k = dP₂ (rP Y) (v.val.val k) +
          (dK (iW (rW Y)) (π k v)).val.val 1) →
      ∃ H : T.toSubmodule →ₗ⋆[ℂ] T.toSubmodule →ₗ[ℂ] ℂ,
        (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
        H.IsSymm ∧ (∀ k v w, H (π k v) (π k w) = H v w) ∧
        ∀ X v w, H (A₁ X v) w + H v (A₂ X w) = 0 := by
  intro T π dK A₁ A₂ hA₁ hA₂
  let : ContinuousMul K := ⟨(contMDiff_mul (I := IK) (n := ∞)).continuous⟩
  let : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ EG)
  let : FiniteDimensional ℝ 𝔨 := inferInstanceAs (FiniteDimensional ℝ EK)
  let γ (l : J) (t : ℝ) := lieGroupExp (I := IK) (t • iW (e l))
  have hγ (l : J) : Continuous (γ l) := (contMDiff_lieGroupExp_smul (iW (e l))).continuous
  have hγ₀ (l : J) : γ l 0 = 1 := by simp [γ, lieGroupExp_zero]
  have htr (l : J) : Continuous (fun p : ℝ × K ↦ γ l p.1 * p.2) :=
    ((hγ l).comp continuous_fst).mul continuous_snd
  let Y (X : 𝔤) (k : K) := LieGroups.lieAdjoint (I := IG) (u k) X
  let a (X : 𝔤) (l : J) (k : K) := e.repr (rW (Y X k)) l
  let Da (X : 𝔤) (l : J) (t : ℝ) (k : K) :=
    e.repr (rW ⁅du (iW (e l)), Y X (γ l t * k)⁆) l
  have ha (X : 𝔤) (l : J) :
      Continuous (a X l) ∧ Continuous (fun p : ℝ × K ↦ Da X l p.1 p.2) ∧
        ∀ t k, HasDerivAt (fun s ↦ a X l (γ l s * k)) (Da X l t k) t := by
    let φ : EG →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (show EG →ₗ[ℝ] ℝ from (e.coord l).comp rW)
    obtain ⟨h₁, h₂, h₃⟩ := compactAdjoint_linearMap_exp_derivative r hr hri u hu φ X (iW (e l))
    exact ⟨h₁, h₂.comp (htr l), h₃⟩
  let ev : T.toSubmodule →ₗ[ℂ] V :=
    (LinearMap.proj (1 : K)).comp ((coindV i σ).subtype.comp T.toSubmodule.subtype)
  let m (X : 𝔤) (k : K) := LinearMap.trace ℝ P (LieAlgebra.ad ℝ P (rP (Y X k)))
  have hdiv (X : 𝔤) (k : K) : (∑ l, Da X l 0 k) = m X k := by
    have hsplit : (rP (Y X k) : 𝔤) + du (iW (rW (Y X k))) = Y X k :=
      DFunLike.congr_fun hG (Y X k)
    have hs := sum_parabolicComplement_bracket_coeff_eq_neg_trace e
      ((du).toLinearMap.comp iW) rW (Y X k)
    have ht := neg_trace_adjoint_parabolicComplement P du iN iW rP rW rN sW
      hG hK hP hW hGtrace hKtrace hN (rP (Y X k)) (rW (Y X k))
    rw [hsplit] at ht
    simpa only [Da, hγ₀, one_mul, LinearMap.comp_apply, LieHom.coe_toLinearMap] using hs.trans ht
  have hEval (dP : P → Module.End ℂ V) (A : 𝔤 → T.toSubmodule → T.toSubmodule)
      (hA : ∀ X v k, let Y := LieGroups.lieAdjoint (I := IG) (u k) X
        (A X v).val.val k = dP (rP Y) (v.val.val k) +
          (dK (iW (rW Y)) (π k v)).val.val 1)
      (X : 𝔤) (v : T.toSubmodule) (k : K) :
      (A X v).val.val k =
        dP (rP (Y X k)) (v.val.val k) + ∑ l, a X l k • ev (dK (iW (e l)) (π k v)) := by
    let L : 𝔨 →ₗ[ℝ] V :=
      { toFun := fun Z ↦ ev (dK Z (π k v))
        map_add' := fun Z Z' ↦ by rw [map_add, LinearMap.add_apply, map_add]
        map_smul' := fun t Z ↦ by
          change ev (dK (t • Z) (π k v)) = t • ev (dK Z (π k v))
          rw [map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower] }
    have hs : iW (rW (Y X k)) = ∑ l, a X l k • iW (e l) := by
      calc
        _ = iW (∑ l, a X l k • e l) := congrArg iW (e.sum_repr (rW (Y X k))).symm
        _ = _ := by simp only [map_sum, map_smul]
    have hL := congrArg L hs
    simp only [map_sum, map_smul] at hL
    rw [hA]
    change dP (rP (Y X k)) (v.val.val k) + L (iW (rW (Y X k))) = _
    rw [hL]
    rfl
  exact exists_invariant_compactInductionHaarHermitianForm_of_mixed_divergence (IK := IK)
    i σ μ b hb (fun l ↦ iW (e l)) a Da (fun X l ↦ (ha X l).1)
    (fun X l ↦ (ha X l).2.1) (fun X l ↦ (ha X l).2.2)
    (fun X k ↦ dP₁ (rP (Y X k))) (fun X k ↦ dP₂ (rP (Y X k))) m hdiv
    (fun X k ↦ hdP (rP (Y X k))) A₁ A₂ (hEval dP₁ A₁ hA₁) (hEval dP₂ A₂ hA₂)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- For compatible parabolic and compact tangent splittings, the Haar
integral of a Hermitian form is infinitesimally invariant when the
normalized inducing term contributes the parabolic adjoint trace.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariant_compactInductionHaarHermitianForm_of_adjoint_split
    (μ : Measure K) [IsFiniteMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Bˣ) (hr : ContMDiff IG 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, B)) r))
    (P : LieSubalgebra ℝ 𝔤)
    (iN : N →ₗ[ℝ] 𝔨) (iW : W →ₗ[ℝ] 𝔨)
    (rP : 𝔤 →ₗ[ℝ] P) (rW : 𝔤 →ₗ[ℝ] W) (rN : 𝔨 →ₗ[ℝ] N) (sW : 𝔨 →ₗ[ℝ] W)
    (e : Module.Basis J ℝ W)
    (hG : P.incl.toLinearMap.comp rP + ((du).toLinearMap.comp iW).comp rW = LinearMap.id)
    (hK : iN.comp rN + iW.comp sW = LinearMap.id)
    (hP : rP.comp P.incl.toLinearMap = LinearMap.id)
    (hW : rW.comp (du).toLinearMap = sW)
    (hGtrace : ∀ X, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 X) = 0)
    (hKtrace : ∀ X, LinearMap.trace ℝ 𝔨 (LieAlgebra.ad ℝ 𝔨 X) = 0)
    (hN : ∀ Z, rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW Z)).comp iN) = 0)
    (dP : P → Module.End ℂ V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hdP : ∀ Y v w, b (dP Y v) w + b v (dP Y w) =
      (LinearMap.trace ℝ P (LieAlgebra.ad ℝ P Y) : ℂ) * b v w)
    (i : C →* K) (σ : Representation ℂ C V) :
    let T := smoothLocallyFinitePart IK (coind i σ)
    let π := T.toRepresentation
    let dK := smoothLocallyFiniteDifferential
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i σ))
    ∀ (A : 𝔤 → T.toSubmodule → T.toSubmodule),
      (∀ X v k, let Y := LieGroups.lieAdjoint (I := IG) (u k) X
        (A X v).val.val k = dP (rP Y) (v.val.val k) +
          (dK (iW (rW Y)) (π k v)).val.val 1) →
      ∃ H : T.toSubmodule →ₗ⋆[ℂ] T.toSubmodule →ₗ[ℂ] ℂ,
        (∀ v w, H v w = ∫ k, b (v.val.val k) (w.val.val k) ∂μ) ∧
        H.IsSymm ∧ (∀ k v w, H (π k v) (π k w) = H v w) ∧
        ∀ X v w, H (A X v) w + H v (A X w) = 0 := by
  intro T π dK A hA
  exact exists_invariant_compactInductionHaarHermitianForm_of_mixed_adjoint_split
    u hu μ r hr hri P iN iW rP rW rN sW e hG hK hP hW hGtrace hKtrace hN dP dP b hb hdP
    i σ A A hA hA

end Hermitian

variable
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- For compatible parabolic and compact tangent splittings, the Haar
pairing is infinitesimally invariant when the normalized inducing term
contributes the parabolic adjoint trace to the Hermitian pairing.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_invariant_compactInductionHaarPairing_of_adjoint_split
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (r : G →* Bˣ) (hr : ContMDiff IG 𝓘(ℝ, B) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, B)) r))
    (P : LieSubalgebra ℝ 𝔤)
    (iN : N →ₗ[ℝ] 𝔨) (iW : W →ₗ[ℝ] 𝔨)
    (rP : 𝔤 →ₗ[ℝ] P) (rW : 𝔤 →ₗ[ℝ] W) (rN : 𝔨 →ₗ[ℝ] N) (sW : 𝔨 →ₗ[ℝ] W)
    (e : Module.Basis J ℝ W)
    (hG : P.incl.toLinearMap.comp rP + ((du).toLinearMap.comp iW).comp rW = LinearMap.id)
    (hK : iN.comp rN + iW.comp sW = LinearMap.id)
    (hP : rP.comp P.incl.toLinearMap = LinearMap.id)
    (hW : rW.comp (du).toLinearMap = sW)
    (hGtrace : ∀ X, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 X) = 0)
    (hKtrace : ∀ X, LinearMap.trace ℝ 𝔨 (LieAlgebra.ad ℝ 𝔨 X) = 0)
    (hN : ∀ Z, rN.comp ((LieAlgebra.ad ℝ 𝔨 (iW Z)).comp iN) = 0)
    (dP : P → Module.End ℂ V)
    (hdP : ∀ Y v w, inner ℂ (dP Y v) w + inner ℂ v (dP Y w) =
      (LinearMap.trace ℝ P (LieAlgebra.ad ℝ P Y) : ℂ) * inner ℂ v w)
    (i : C →* K) (σ : Representation ℂ C V) :
    let T := smoothLocallyFinitePart IK (coind i σ)
    let π := T.toRepresentation
    let dK := smoothLocallyFiniteDifferential
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i σ))
    ∀ (A : 𝔤 → T.toSubmodule → T.toSubmodule),
      (∀ X v k, let Y := LieGroups.lieAdjoint (I := IG) (u k) X
        (A X v).val.val k = dP (rP Y) (v.val.val k) +
          (dK (iW (rW Y)) (π k v)).val.val 1) →
      ∃ H : InnerProductSpace.Core ℂ T.toSubmodule,
        (∀ v w, H.inner v w = ∫ k, inner ℂ (v.val.val k) (w.val.val k) ∂μ) ∧
        (∀ k v w, H.inner (π k v) (π k w) = H.inner v w) ∧
        ∀ X v w, H.inner (A X v) w + H.inner v (A X w) = 0 := by
  intro T π dK A hA
  let : ContinuousMul K := ⟨(contMDiff_mul (I := IK) (n := ∞)).continuous⟩
  let : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ EG)
  let : FiniteDimensional ℝ 𝔨 := inferInstanceAs (FiniteDimensional ℝ EK)
  let γ (l : J) (t : ℝ) := lieGroupExp (I := IK) (t • iW (e l))
  have hγ (l : J) : Continuous (γ l) := (contMDiff_lieGroupExp_smul (iW (e l))).continuous
  have hγ₀ (l : J) : γ l 0 = 1 := by simp [γ, lieGroupExp_zero]
  have htr (l : J) : Continuous (fun p : ℝ × K ↦ γ l p.1 * p.2) :=
    ((hγ l).comp continuous_fst).mul continuous_snd
  let Y (X : 𝔤) (k : K) := LieGroups.lieAdjoint (I := IG) (u k) X
  let a (X : 𝔤) (l : J) (k : K) := e.repr (rW (Y X k)) l
  let Da (X : 𝔤) (l : J) (t : ℝ) (k : K) :=
    e.repr (rW ⁅du (iW (e l)), Y X (γ l t * k)⁆) l
  have ha (X : 𝔤) (l : J) :
      Continuous (a X l) ∧ Continuous (fun p : ℝ × K ↦ Da X l p.1 p.2) ∧
        ∀ t k, HasDerivAt (fun s ↦ a X l (γ l s * k)) (Da X l t k) t := by
    let φ : EG →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (show EG →ₗ[ℝ] ℝ from (e.coord l).comp rW)
    obtain ⟨h₁, h₂, h₃⟩ := compactAdjoint_linearMap_exp_derivative r hr hri u hu φ X (iW (e l))
    exact ⟨h₁, h₂.comp (htr l), h₃⟩
  let ev : T.toSubmodule →ₗ[ℂ] V :=
    (LinearMap.proj (1 : K)).comp ((coindV i σ).subtype.comp T.toSubmodule.subtype)
  have hev (k : K) (v : T.toSubmodule) : ev (π k v) = v.val.val k := by
    change v.val.val (1 * k) = _
    rw [one_mul]
  let Dv (l : J) (v : T.toSubmodule) (t : ℝ) (k : K) :=
    ev (dK (iW (e l)) (π (γ l t * k) v))
  have hv (l : J) (v : T.toSubmodule) :
      Continuous (fun p : ℝ × K ↦ Dv l v p.1 p.2) ∧
        ∀ t k, HasDerivAt (fun s ↦ v.val.val (γ l s * k)) (Dv l v t k) t := by
    obtain ⟨h, hd⟩ := smoothLocallyFiniteOrbit_linearMap_exp_derivative (IK := IK) π
      (isSmoothLocallyFinite_smoothLocallyFinitePart (I := IK) (coind i σ)) ev (iW (e l)) v
    refine ⟨h.comp (htr l), fun t k ↦ ?_⟩
    simpa only [hev] using hd t k
  let m (X : 𝔤) (k : K) := LinearMap.trace ℝ P (LieAlgebra.ad ℝ P (rP (Y X k)))
  have hdiv (X : 𝔤) (k : K) : (∑ l, Da X l 0 k) = m X k := by
    have hsplit : (rP (Y X k) : 𝔤) + du (iW (rW (Y X k))) = Y X k :=
      DFunLike.congr_fun hG (Y X k)
    have hs := sum_parabolicComplement_bracket_coeff_eq_neg_trace e
      ((du).toLinearMap.comp iW) rW (Y X k)
    have ht := neg_trace_adjoint_parabolicComplement P du iN iW rP rW rN sW
      hG hK hP hW hGtrace hKtrace hN (rP (Y X k)) (rW (Y X k))
    rw [hsplit] at ht
    simpa only [Da, hγ₀, one_mul, LinearMap.comp_apply, LieHom.coe_toLinearMap] using hs.trans ht
  have hEval (X : 𝔤) (v : T.toSubmodule) (k : K) :
      (A X v).val.val k =
        dP (rP (Y X k)) (v.val.val k) + ∑ l, a X l k • Dv l v 0 k := by
    let L : 𝔨 →ₗ[ℝ] V :=
      { toFun := fun Z ↦ ev (dK Z (π k v))
        map_add' := fun Z Z' ↦ by rw [map_add, LinearMap.add_apply, map_add]
        map_smul' := fun t Z ↦ by
          change ev (dK (t • Z) (π k v)) = t • ev (dK Z (π k v))
          rw [map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower] }
    have hs : iW (rW (Y X k)) = ∑ l, a X l k • iW (e l) := by
      calc
        _ = iW (∑ l, a X l k • e l) := congrArg iW (e.sum_repr (rW (Y X k))).symm
        _ = _ := by simp only [map_sum, map_smul]
    have hL := congrArg L hs
    simp only [map_sum, map_smul] at hL
    rw [hA]
    change dP (rP (Y X k)) (v.val.val k) + L (iW (rW (Y X k))) = _
    rw [hL]
    simp only [L, Dv, hγ₀, one_mul]
    rfl
  have h := exists_invariant_compactInductionHaarPairing_of_divergence (IK := IK) i σ μ
    γ hγ hγ₀ a Da (fun X l ↦ (ha X l).1) (fun X l ↦ (ha X l).2.1)
    (fun X l ↦ (ha X l).2.2) (fun X k ↦ dP (rP (Y X k))) m hdiv
    (fun X k ↦ hdP (rP (Y X k))) Dv (fun l v ↦ (hv l v).1) (fun l v ↦ (hv l v).2) A hEval
  exact h

end Langlands.RealCoveringGroups
