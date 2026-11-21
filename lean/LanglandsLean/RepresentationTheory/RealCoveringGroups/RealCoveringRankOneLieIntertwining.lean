import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealRankOneLieIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootKernelRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootRotationSubspace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials

/-!
# Real rank-one Lie intertwining on the prescribed cover

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The original covering-group root geometry supplies the Borel
decomposition and reflected parameter identities for every real s > 0.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7900000 in
/-- The original covering-group root geometry supplies the Borel
decomposition and reflected parameter identities for every real s > 0.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem covering_real_rankOne_integral_intertwines_lieAction
    {E EG EB EK G G₀ A M V D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace EG G₀]
    [LieGroup 𝓘(ℝ, EG) ∞ G₀]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, E) ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EK) ∞ k)
    (q : G →* G₀) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ q)
    (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (he : ∀ X, e X = LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, EG)) q X)
    (R : G₀ →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G₀) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G₀) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (q.comp B.subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y, hY⟩)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      (q.comp K.subtype) (φ α) r)
    (Φ : RealCoveringGroup.RealSL 2 →* G₀)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) {s : ℝ} (hs : 0 < s)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = (s : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots η
    ∀ (L : V →ₗ[ℂ] V) (T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation),
      (∀ f : P.toSubmodule, (T f).val.val (1 : G) =
        L (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) • f.val.val (r t : G))) →
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) (f : P.toSubmodule),
        T (dP X f) = dQ X (T f) := by
  intro roots Hα αA η P Q dP dQ L T hT
  classical
  let I := 𝓘(ℝ, E)
  let I₀ := 𝓘(ℝ, EG)
  let IB := 𝓘(ℝ, EB)
  let IK := 𝓘(ℝ, EK)
  let L₀ := GroupLieAlgebra I₀ G₀
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let qB := q.comp B.subtype
  let hqB : ContMDiff IB I₀ ∞ qB := hq.comp hB
  let j := LieGroups.homLieHom (I := IB) (J := I₀) qB hqB
  let dB : GroupLieAlgebra IB B →L[ℝ] GroupLieAlgebra I G := mfderiv IB I B.subtype 1
  have hjcomp (Y : GroupLieAlgebra IB B) : j Y = e (dB Y) := by
    change LieGroups.homLieDifferential (I := IB) (J := I₀) (q.comp B.subtype) Y =
      e (LieGroups.homLieDifferential (I := IB) (J := I) B.subtype Y)
    rw [he, LieGroups.homLieDifferential_comp B.subtype q hB hq]
    rfl
  let : Finite B.subtype.ker := by
    rw [Subgroup.ker_subtype]
    infer_instance
  have hdBi : Function.Injective dB := injective_mfderiv_of_finite_ker B.subtype hB
  have hj : Function.Injective j := by
    intro Y Z hYZ
    exact hdBi (e.injective ((hjcomp Y).symm.trans (hYZ.trans (hjcomp Z))))
  have hαH := original_normalized_root_cartan_pairing_two a ϑ ha α
    (φ α) (hφ α) (hH α) (hE α) (hτ α)
  obtain ⟨YH, YE, hYH, hYE, hspan⟩ := exists_borel_rank_one_decomposition
    a H₀ α hSimple.1 (φ α) (hφ α) (hH α) hαH (hE α) j.toLinearMap hj hBimage
  let C := ((LinearMap.ker (α.1 : a →ₗ[ℝ] ℝ)).map a.incl.toLinearMap).comap j.toLinearMap
  let S₀ : Submodule ℝ L₀ := ⨆ β : {β : a.root // 0 < β.1 H₀ ∧ β ≠ α},
    (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let S := S₀.comap j.toLinearMap
  let N : Submodule ℝ L₀ := ⨆ β : {β : a.root // 0 < β.1 H₀},
    (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  let Dlog : GroupLieAlgebra IB B →ₗ[ℝ] A :=
    (mfderiv IB 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1).toLinearMap
  let ψ := e.symm.toLieHom.comp (φ α)
  have hψ (X) : e (ψ X) = φ α X := e.apply_symm_apply (φ α X)
  have hYH' : dB YH = ψ sl2H := e.injective ((hjcomp YH).symm.trans (hYH.trans (hψ _).symm))
  have hYE' : dB YE = ψ sl2E := e.injective ((hjcomp YE).symm.trans (hYE.trans (hψ _).symm))
  obtain ⟨hr', hAd⟩ := covering_rootRotation_lieAdjoint_cartan_and_upper
    I I₀ IK K.subtype hK q hq e he (φ α) r hr Φ hΦ hdΦ
  have hAdq (t : ℝ) (X : GroupLieAlgebra I G) :
      e (LieGroups.lieAdjoint (I := I) (r t : G) X) =
        LieGroups.lieAdjoint (I := I₀) (q (r t : G)) (e X) := by
    rw [he, he X]
    exact LieGroups.homLieDifferential_adjoint q hq (r t : G) X
  let RB := R.comp qB
  have hRB : ContMDiff IB 𝓘(ℝ, D) ∞ RB := hR.comp hqB
  let : Finite R.ker := by rw [MonoidHom.ker_eq_bot R hRi]; infer_instance
  have hRd : Function.Injective (LieGroups.homLieDifferential (I := I₀) (J := 𝓘(ℝ, D)) R) :=
    injective_mfderiv_of_finite_ker R hR
  have hRBd : Function.Injective (LieGroups.homLieDifferential (I := IB) (J := 𝓘(ℝ, D)) RB) := by
    change Function.Injective (LieGroups.homLieDifferential (I := IB) (J := 𝓘(ℝ, D)) (R.comp qB))
    rw [LieGroups.homLieDifferential_comp qB R hqB hR]
    exact hRd.comp hj
  have hDlog (Y Z : GroupLieAlgebra IB B) : Dlog ⁅Y, Z⁆ = 0 :=
    vectorCharacter_mfderiv_lie_eq_zero IB RB hRB hRBd logA hlog Y Z
  have hlogN (Y : GroupLieAlgebra IB B) (hY : j Y ∈ N) : Dlog Y = 0 :=
    linearCharacter_eq_zero_of_ambient_positive_root_sum j hj Dlog hDlog a H₀ hBimage Y hY
  have hSN : S₀ ≤ N := iSup_le fun β ↦ le_iSup_of_le
    (⟨β.1, β.property.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl
  have hjrange : j.toLinearMap.range = a.toSubmodule ⊔ N := hBimage
  have hNB : N ≤ j.toLinearMap.range := by rw [hjrange]; exact le_sup_right
  have hlogS (W : GroupLieAlgebra IB B) (hW : W ∈ S) : Dlog W = 0 :=
    hlogN W (hSN hW)
  have hlogE : Dlog YE = 0 := by
    apply hlogN
    change j YE = φ α sl2E at hYE
    rw [hYE]
    exact (le_iSup_of_le (⟨α, hSimple.1⟩ : {β : a.root // 0 < β.1 H₀}) le_rfl :
      (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ N)
        (weightSpace_le_genWeightSpace _ _ (hE α))
  have hpres (W : GroupLieAlgebra IB B) (hW : W ∈ S) (t : ℝ) :
      ∃ Y : GroupLieAlgebra IB B,
        LieGroups.lieAdjoint (I := I) (r t : G) (dB W) = dB Y ∧ Dlog Y = 0 := by
    have h := projected_simple_rootRotation_preserves_other_positive_root_sum I₀ IK
      (q.comp K.subtype) (hq.comp hK) R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg α hSimple
        r hr (j W) hW t
    obtain ⟨Y, hY⟩ := hNB (hSN h)
    change j Y = LieGroups.lieAdjoint (I := I₀) (q (r t : G)) (j W) at hY
    refine ⟨Y, e.injective ?_, hlogN Y (hY.symm ▸ hSN h)⟩
    change e (LieGroups.lieAdjoint (I := I) (r t : G) (dB W)) = e (dB Y)
    rw [hAdq, ← hjcomp, ← hjcomp, hY]
  have hC (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) :
      ∃ X : a, α.1 X = 0 ∧ (X : L₀) = j Z := hZ
  have hfix (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) (t : ℝ) :
      LieGroups.lieAdjoint (I := I) (r t : G) (dB Z) = dB Z := by
    obtain ⟨X, hX, heq⟩ := hC Z hZ
    apply e.injective
    change e (LieGroups.lieAdjoint (I := I) (r t : G) (dB Z)) = e (dB Z)
    rw [hAdq, ← hjcomp, ← heq]
    exact projected_rootRotation_fixes_cartan_root_kernel I₀ IK
      (q.comp K.subtype) (hq.comp hK) R hR hRi a ϑ ha
        (α.1 : a →ₗ[ℝ] ℝ) (φ α) (hE α) (hτ α) r hr X hX t
  have hDlogC (Z : GroupLieAlgebra IB B) (X : a) (hZ : j Z = (X : L₀)) :
      Dlog Z = c₀ X := by
    have hmem : j Z ∈ a := hZ.symm ▸ X.property
    exact (hlogCartan Z hmem).trans (congrArg c₀ (Subtype.ext hZ))
  have hparamC (Z : GroupLieAlgebra IB B) (hZ : Z ∈ C) : ν (Dlog Z) = η (Dlog Z) := by
    obtain ⟨X, hX, heq⟩ := hC Z hZ
    rw [hDlogC Z X heq.symm]
    change ν (c₀ X) = ν (c₀ X) - ν Hα * (α.1 (c₀.symm (c₀ X)) : ℂ)
    rw [c₀.symm_apply_apply, hX, Complex.ofReal_zero, mul_zero, sub_zero]
  have hlogH : Dlog YH = Hα := hDlogC YH ⟨φ α sl2H, hH α⟩ hYH
  let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ β ∈ roots, β)
  obtain ⟨htwo, hρ, _⟩ := original_simple_root_normalized_parameter_coordinates
    a ϑ ha φ hφ hH hE hτ H₀ hreg c₀ α hSimple
  have hsource : (ν + ρ₀) (Dlog YH) = ((s + 1 : ℝ) : ℂ) := by
    rw [hlogH, LinearMap.add_apply, hν, hρ]
    push_cast
    ring
  have htarget : (η + ρ₀) (Dlog YH) = -((s - 1 : ℝ) : ℂ) := by
    rw [hlogH]
    change (ν Hα - ν Hα * (αA Hα : ℂ)) + ρ₀ Hα = _
    rw [htwo, hν, hρ]
    push_cast
    ring
  have hsum := surjective_tangent_sum_of_smooth_product_factors B K hB hK b k hBK hb hk
  exact realSineKernel_intertwines_lieAction_of_borel_decomposition
    I B K IB IK hB hK (fun g ↦ ⟨b g, k g, hBK g⟩) hsum m hm logA δ hlog roots ν η
      ψ r hr' (fun t ↦ (hAd t).1) (fun t ↦ (hAd t).2)
      YH YE hYH' hYE' C S hspan hfix hpres hlogS hlogE hparamC hs
      hsource htarget L T hT

end Langlands.RealCoveringGroups
