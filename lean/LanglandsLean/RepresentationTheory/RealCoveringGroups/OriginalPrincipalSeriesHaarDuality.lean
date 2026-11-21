import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedInducingDuality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactPreservesUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInductionTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness

/-! # Haar pairing for the two normalized principal series -/

noncomputable section

open Representation MeasureTheory
open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Compact restriction identifies the original principal series with the
same compact representation at every parameter and transports the
original Lie algebra actions to that space.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_common_compact_normalizedPrincipalSeries_actions
    {EG EB EK G A M V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M V) (κ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) = κ.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff (Chart EG) (Chart EB) ∞ b) (hk : ContMDiff (Chart EG) (Chart EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ)) :
    let i := (B.comap K.subtype).subtype
    let σ := κ.comp i
    let : Module ℝ (coindV i σ) := Module.restrictScalars ℝ ℂ (coindV i σ)
    let : IsScalarTower ℝ ℂ (coindV i σ) := by
      constructor
      intro x z v
      apply Subtype.ext
      funext u
      change (x • z) • v.val u = x • (z • v.val u)
      exact smul_assoc x z (v.val u)
    let T := smoothLocallyFinitePart (Chart EK) (coind i σ)
    let : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i σ) T.toSubmodule
    ∀ η : A →ₗ[ℝ] ℂ,
      let P := normalizedPrincipalSeries (Chart EG) B K m logA δ roots η
      let d := normalizedPrincipalSeriesLieAction (Chart EG) B K m logA δ roots η
      ∃ e : Equiv T.toRepresentation P.toRepresentation,
        ∃ F : (ℂ ⊗[ℝ] GroupLieAlgebra (Chart EG) G) →ₗ⁅ℂ⁆ Module.End ℂ T.toSubmodule,
          (∀ f (u : K), (e f).val.val (u : G) = f.val.val u) ∧
          (∀ X f, e (F X f) = d X (e f)) ∧
          (∀ k X f, T.toRepresentation k (F X f) =
            F (complexifiedGroupAdjoint (I := Chart EG) K.subtype k X) (T.toRepresentation k f)) ∧
          ∀ Z : GroupLieAlgebra (Chart EK) K,
            F (1 ⊗ₜ[ℝ] mfderiv (Chart EK) (Chart EG) K.subtype 1 Z) =
              smoothLocallyFiniteDifferential
                (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK) (coind i σ)) Z := by
  intro i σ _ _ T _ η P d
  have hT := isSmoothLocallyFinite_smoothLocallyFinitePart (I := Chart EK) (coind i σ)
  obtain ⟨e, he⟩ : ∃ e : Equiv T.toRepresentation P.toRepresentation,
      ∀ (f : T.toSubmodule) (u : K), (e f).val.val (u : G) = f.val.val u := by
    obtain ⟨e, he, _⟩ := exists_common_compact_principalSeries_of_discrete_cartan
      B K m logA hm hlog δ κ hlogM hres b k hBK hb hk roots η
    have hU : T = smoothFiniteCoinducedSubrepresentation (Chart EK) (MonoidHom.id K) i σ :=
      smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced (Chart EK) i σ
    let e₀ : Equiv T.toRepresentation
        (smoothFiniteCoinducedSubrepresentation (Chart EK) (MonoidHom.id K) i σ).toRepresentation :=
      { toLinearEquiv :=
          { toFun := fun f ↦ ⟨f.val, by rw [← hU]; exact f.property⟩
            invFun := fun f ↦ ⟨f.val, by rw [hU]; exact f.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    refine ⟨e₀.trans e.symm, fun f u ↦ ?_⟩
    have hh := he (e.symm (e₀ f)) u
    rw [e.apply_symm_apply] at hh
    exact hh.symm
  obtain ⟨F, hF, hCov, hActK⟩ := exists_differentiatedInducedAction_transport
    (IG := Chart EG) (IK := Chart EK) K.subtype B.subtype
    (normalizedInducingRepresentation m logA δ roots η) hK T.toRepresentation hT e
  exact ⟨e, F, he, hF, hCov, hActK⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The Haar integral on the compact realization pairs the actual normalized
principal series at negative conjugate parameters.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_original_normalizedPrincipalSeries_mixed_haar
    {EG EB EK G A M V R : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (B K : Subgroup G) [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
    [ChartedSpace EB B] [LieGroup (Chart EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK] [CompleteSpace EK]
    [ChartedSpace EK K] [LieGroup (Chart EK) ∞ K]
    (hB : ContMDiff (Chart EB) (Chart EG) ∞ B.subtype)
    (hK : ContMDiff (Chart EK) (Chart EG) ∞ K.subtype)
    (hBi : Function.Injective (LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype))
    (hKi : Function.Injective (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype))
    (hspan : (LieGroups.homLieDifferential (I := Chart EB) (J := Chart EG) B.subtype).toLinearMap.range ⊔
      (LieGroups.homLieDifferential (I := Chart EK) (J := Chart EG) K.subtype).toLinearMap.range = ⊤)
    (hGt : ∀ (X : GroupLieAlgebra (Chart EG) G), LinearMap.trace ℝ (GroupLieAlgebra (Chart EG) G)
      (LieAlgebra.ad ℝ (GroupLieAlgebra (Chart EG) G) X) = 0)
    (β : LinearMap.BilinForm ℝ (GroupLieAlgebra (Chart EK) K))
    (hβs : β.IsSymm) (hβp : ∀ X ≠ 0, 0 < β X X)
    (hβi : ∀ (X Y Z : GroupLieAlgebra (Chart EK) K), β ⁅X, Y⁆ Z = -β Y ⁅X, Z⁆)
    (r : G →* Rˣ) (hr : ContMDiff (Chart EG) (Chart R) ∞ r)
    (hri : Function.Injective (LieGroups.homLieDifferential (I := Chart EG) (J := Chart R) r))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M V) (κ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) = κ.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff (Chart EG) (Chart EB) ∞ b) (hk : ContMDiff (Chart EG) (Chart EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (htrace : ∀ Y : GroupLieAlgebra (Chart EB) B,
      (∑ α ∈ roots, α) (mfderiv (Chart EB) (Chart A) (fun y : B ↦ (logA y).toAdd) 1 Y) =
        LinearMap.trace ℝ (GroupLieAlgebra (Chart EB) B) (LieAlgebra.ad ℝ (GroupLieAlgebra (Chart EB) B) Y))
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (bV : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hbV : bV.IsSymm)
    (ν : A →ₗ[ℝ] ℂ) :
    let ν' := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
    let P η := normalizedPrincipalSeries (Chart EG) B K m logA δ roots η
    let d η := normalizedPrincipalSeriesLieAction (Chart EG) B K m logA δ roots η
    ∃ H : (P ν).toSubmodule →ₗ⋆[ℂ] (P ν').toSubmodule →ₗ[ℂ] ℂ,
      (∀ v w, H v w = ∫ u : K, bV (v.val.val (u : G)) (w.val.val (u : G)) ∂μ) ∧
      (∀ u v w, H ((P ν).toRepresentation u v) ((P ν').toRepresentation u w) = H v w) ∧
      ∀ (X : GroupLieAlgebra (Chart EG) G) v w,
        H (d ν (1 ⊗ₜ[ℝ] X) v) w + H v (d ν' (1 ⊗ₜ[ℝ] X) w) = 0 := by
  intro ν' P d
  let C := B.comap K.subtype
  let i := C.subtype
  let σ := κ.comp i
  let : Module ℝ (coindV i σ) := Module.restrictScalars ℝ ℂ (coindV i σ)
  let : IsScalarTower ℝ ℂ (coindV i σ) := by
    constructor
    intro x z v
    apply Subtype.ext
    funext u
    change (x • z) • v.val u = x • (z • v.val u)
    exact smul_assoc x z (v.val u)
  let T := smoothLocallyFinitePart (Chart EK) (coind i σ)
  let : AddCommGroup T.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := coindV i σ) T.toSubmodule
  have hActions := exists_common_compact_normalizedPrincipalSeries_actions
    B K hK m logA hm hlog δ κ hlogM hres b k hBK hb hk roots
  choose e F he hF hCov hActK using hActions
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  let D (η : A →ₗ[ℝ] ℂ) (Y : GroupLieAlgebra (Chart EB) B) : Module.End ℂ V :=
    ((η + ρ) (mfderiv (Chart EB) (Chart A) (fun y : B ↦ (logA y).toAdd) 1 Y)) • LinearMap.id
  have hD (Y : GroupLieAlgebra (Chart EB) B) (v w : V) :
      bV (D ν Y v) w + bV v (D ν' Y w) =
        (LinearMap.trace ℝ (GroupLieAlgebra (Chart EB) B)
          (LieAlgebra.ad ℝ (GroupLieAlgebra (Chart EB) B) Y) : ℂ) * bV v w := by
    have h := normalizedInducingRepresentation_mfderiv_one_pair_negConj
      (Chart EB) m logA δ roots ν hm hlog bV v w Y
    dsimp only at h
    rw [normalizedInducingRepresentation_mfderiv_one (Chart EB) m logA δ roots ν hm hlog,
      normalizedInducingRepresentation_mfderiv_one (Chart EB) m logA δ roots ν' hm hlog,
      htrace] at h
    exact h
  have hActB (η : A →ₗ[ℝ] ℂ) (Y : GroupLieAlgebra (Chart EB) B) (f : T.toSubmodule) :
      (F η (1 ⊗ₜ[ℝ] LieGroups.homLieHom B.subtype hB Y) f).val.val (1 : K) =
        D η Y (f.val.val 1) := by
    have h₁ := (he η (F η (1 ⊗ₜ[ℝ] LieGroups.homLieHom B.subtype hB Y) f) 1).symm
    have hF' := hF η (1 ⊗ₜ[ℝ] LieGroups.homLieHom B.subtype hB Y) f
    change e η (F η (1 ⊗ₜ[ℝ] LieGroups.homLieHom B.subtype hB Y) f) =
      d η (1 ⊗ₜ[ℝ] LieGroups.homLieHom B.subtype hB Y) (e η f) at hF'
    rw [hF'] at h₁
    have h₂ := original_normalizedPrincipalSeries_borel_identity_value_of_discrete_cartan
      (Chart EG) B K (Chart EB) hB m logA δ hm hlog roots η (e η f) Y
    have h₃ := he η f 1
    simp only [Subgroup.coe_one] at h₁ h₃
    exact h₁.trans (h₂.trans (congrArg (D η Y) h₃))
  obtain ⟨H, hH, _, hHK, hHL⟩ := by
    exact exists_invariantHaarPairing_parabolicCompact_of_mixed
      B.subtype hB K.subtype hK i σ hBi hKi hspan hGt β hβs hβp hβi μ r hr hri bV hbV
      (D ν) (D ν') hD (F ν) (F ν') (hCov ν) (hCov ν') (hActK ν) (hActK ν')
      (hActB ν) (hActB ν')
  refine ⟨(H.compl₂ (e ν').symm.toLinearEquiv.toLinearMap).comp (e ν).symm.toLinearEquiv.toLinearMap,
    ?_, ?_, ?_⟩
  · intro v w
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, hH]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u ↦ ?_
    change bV (((e ν).symm v).val.val u) (((e ν').symm w).val.val u) = _
    have hv := he ν ((e ν).symm v) u
    have hw := he ν' ((e ν').symm w) u
    rw [(e ν).apply_symm_apply] at hv
    rw [(e ν').apply_symm_apply] at hw
    rw [← hv, ← hw]
  · intro u v w
    change H ((e ν).symm ((P ν).toRepresentation u v))
      ((e ν').symm ((P ν').toRepresentation u w)) = H ((e ν).symm v) ((e ν').symm w)
    have hv : (e ν).symm ((P ν).toRepresentation u v) =
        T.toRepresentation u ((e ν).symm v) :=
      (e ν).symm.toIntertwiningMap.isIntertwining _ _ u v
    have hw : (e ν').symm ((P ν').toRepresentation u w) =
        T.toRepresentation u ((e ν').symm w) :=
      (e ν').symm.toIntertwiningMap.isIntertwining _ _ u w
    rw [hv, hw]
    exact hHK _ _ _
  · intro X v w
    change H ((e ν).symm (d ν (1 ⊗ₜ[ℝ] X) v)) ((e ν').symm w) +
      H ((e ν).symm v) ((e ν').symm (d ν' (1 ⊗ₜ[ℝ] X) w)) = 0
    have hv : (e ν).symm (d ν (1 ⊗ₜ[ℝ] X) v) = F ν (1 ⊗ₜ[ℝ] X) ((e ν).symm v) := by
      apply (show Function.Injective (e ν) from (e ν).injective)
      rw [(e ν).apply_symm_apply]
      have h := hF ν (1 ⊗ₜ[ℝ] X) ((e ν).symm v)
      change e ν (F ν (1 ⊗ₜ[ℝ] X) ((e ν).symm v)) =
        d ν (1 ⊗ₜ[ℝ] X) (e ν ((e ν).symm v)) at h
      rw [(e ν).apply_symm_apply] at h
      exact h.symm
    have hw : (e ν').symm (d ν' (1 ⊗ₜ[ℝ] X) w) = F ν' (1 ⊗ₜ[ℝ] X) ((e ν').symm w) := by
      apply (show Function.Injective (e ν') from (e ν').injective)
      rw [(e ν').apply_symm_apply]
      have h := hF ν' (1 ⊗ₜ[ℝ] X) ((e ν').symm w)
      change e ν' (F ν' (1 ⊗ₜ[ℝ] X) ((e ν').symm w)) =
        d ν' (1 ⊗ₜ[ℝ] X) (e ν' ((e ν').symm w)) at h
      rw [(e ν').apply_symm_apply] at h
      exact h.symm
    rw [hv, hw]
    exact hHL _ _ _

end Langlands.RealCoveringGroups

