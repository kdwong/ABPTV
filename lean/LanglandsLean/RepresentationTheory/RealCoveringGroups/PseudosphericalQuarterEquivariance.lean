import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalLinearAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterOperator

/-! # Quarter-rotation equivariance of the prescribed linear action -/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi
    (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))

local notation "k" => GroupLieAlgebra IK K̃[C, θ]

omit [BoundarylessManifold IG G] [T2Space G] [IsTopologicalGroup E] [T2Space E]
  [FiniteDimensional ℝ EK] [BoundarylessManifold IK K̃[C, θ]]
  [IsKilling ℝ (GroupLieAlgebra IG G)] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] in
set_option backward.isDefEq.respectTransparency false in
/-- A conjugation relation between normalized rotations induces the same
relation on their tangent vectors, with a sign if the parameter is reversed.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
theorem lieAdjoint_compactRootVector_of_conj
    (x : K̃[C, θ]) (α β : a.root) (ε : Bool)
    (hc : ∀ t : ℝ, x * γ α t * x⁻¹ = γ β (if ε then t else -t)) :
    LieGroups.lieAdjoint (I := IK) x (compactRootVectors hR α) =
      if ε then compactRootVectors hR β else -compactRootVectors hR β := by
  let c := (MulAut.conj x).toMonoidHom
  let η (t : ℝ) := γ β (if ε then t else -t)
  have hγ (j : a.root) := (hR.2.2.2.2.2 j).2.1
  have hη : η 0 = 1 := by simp [η, (hγ β).2.1]
  have hfun : (c : K̃[C, θ] → K̃[C, θ]) ∘ γ α = η := funext hc
  have hconj : ContMDiff IK IK ∞ c := LieGroups.contMDiff_conjugation (I := IK) x
  have hd := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := IK) (I'' := IK)
    (x := (0 : ℝ)) (f := γ α) (g := (c : K̃[C, θ] → K̃[C, θ]))
    (hconj.mdifferentiableAt (by simp)) ((hγ α).1.mdifferentiableAt (by simp))
    (hγ α).2.1 (1 : ℝ)
  rw [hfun] at hd
  change rootCompactGenerator (I := IK) η hη =
    LieGroups.lieAdjoint (I := IK) x (compactRootVectors hR α) at hd
  cases ε
  · exact hd.symm.trans (rootCompactGenerator_reverse (γ β) (hγ β).1 (hγ β).2.1)
  · exact hd.symm

variable {V A : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance quarterEquivarianceRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

set_option maxHeartbeats 1600000 in
/-- The quarter operator intertwines the prescribed linear action with the
actual adjoint action of the quarter rotation on the compact Lie algebra.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
theorem pseudosphericalLinearAction_quarter_equivariant
    (b : (IsKilling.rootSystem a).Base)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ) (α : a.root) (X : k) :
    pseudosphericalQuarterOperator δ (prescribedRootElements hR α) *
        pseudosphericalLinearAction hR hp hi ha b δ X =
      pseudosphericalLinearAction hR hp hi ha b δ
        (LieGroups.lieAdjoint (I := IK) (γ α (Real.pi / 2)) X) *
          pseudosphericalQuarterOperator δ (prescribedRootElements hR α) := by
  let P := IsKilling.rootSystem a
  let Z := compactRootVectors hR
  let m := prescribedRootElements hR
  let j := coveredCartanInclusion hR
  let t := Real.pi / 2
  let q := γ α t
  let U := pseudosphericalQuarterOperator δ (m α)
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  have hD (j : a.root) : D (Z j) = pseudosphericalEndpointOperator δ (m j) :=
    pseudosphericalLinearAction_apply_root hR hp hi ha b δ j
  have hγ (β : a.root) := (hR.2.2.2.2.2 β).2.1
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext
    (congrArg (fun x : K̃[C, θ] ↦ (x : E)) h)
  have hπ (β : a.root) : j (m β) = γ β Real.pi := Subtype.ext rfl
  have hqq : q * q = j (m α) := by
    change γ α t * γ α t = j (m α)
    rw [← (hγ α).2.2.1, hπ, show t + t = Real.pi by dsimp [t]; ring]
  have hz : δ (preimageCover C M).z = -1 := by
    ext v
    exact hg v
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hroot (β : a.root) : U * D (Z β) =
      D (LieGroups.lieAdjoint (I := IK) q (Z β)) * U := by
    obtain ⟨ε, hsign⟩ : ∃ ε : Bool, ∀ s : ℝ,
        j (m β) * γ α s * (j (m β))⁻¹ = γ α (if ε then s else -s) := by
      rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm (m β) α with h | h
      · exact ⟨true, fun s ↦ Subtype.ext (h s)⟩
      · exact ⟨false, fun s ↦ Subtype.ext (h s)⟩
    have hconj : m β * m α * (m β)⁻¹ = if ε then m α else (m α)⁻¹ := by
      apply hj
      rw [map_mul, map_mul, map_inv]
      cases ε
      · simpa only [Bool.false_eq_true, if_false, hπ, (hγ α).map_neg, map_inv] using hsign Real.pi
      · simpa only [if_true, hπ] using hsign Real.pi
    have hprod : q * j (m β) * q⁻¹ = j (if ε then m β else m α * m β) := by
      cases ε
      · have hshift : j (m β) * q⁻¹ = q * j (m β) := by
          apply (mul_inv_eq_iff_eq_mul).mp
          simpa only [Bool.false_eq_true, if_false, (hγ α).map_neg, neg_neg] using hsign (-t)
        simp only [Bool.false_eq_true, if_false]
        rw [mul_assoc q, hshift, ← mul_assoc, hqq, map_mul]
      · have hc : j (m β) * q = q * j (m β) :=
          (mul_inv_eq_iff_eq_mul).mp (hsign t)
        simp only [if_true]
        rw [← hc, mul_inv_cancel_right]
    let β' := P.reflectionPerm α β
    obtain ⟨ε', hcurve⟩ :=
      normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp ha ρ hρ hρi β α
    let y := if ε' then m β' else (m β')⁻¹
    have hy : j y = q * j (m β) * q⁻¹ := by
      have he := (hcurve Real.pi).symm
      change γ β' (if ε' then Real.pi else -Real.pi) = q * γ β Real.pi * q⁻¹ at he
      cases ε'
      · simpa only [y, Bool.false_eq_true, if_false, map_inv, hπ, (hγ β').map_neg] using he
      · simpa only [y, if_true, hπ] using he
    have he := pseudosphericalQuarterOperator_mul_endpoint δ (m α) (m β)
      (preimageCover C M).z hz
      (prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α)) (hps.2 α) ε hconj
    rw [← hj (hy.trans hprod)] at he
    have hEnd := pseudosphericalEndpointOperator_semiconj δ (m β) y U he
    have hZ := lieAdjoint_compactRootVector_of_conj hR q β β' ε' hcurve
    rw [hZ, hD β]
    change U * pseudosphericalEndpointOperator δ (m β) =
      D (if ε' then Z β' else -Z β') * U
    cases ε'
    · simpa only [y, Bool.false_eq_true, if_false, map_neg, hD β',
        pseudosphericalEndpointOperator_inv] using hEnd
    · simpa only [y, if_true, hD β'] using hEnd
  let A := (LieGroups.lieAdjoint (I := IK) q).toLinearMap
  let left := (LinearMap.mulLeft ℝ U).comp D
  let right := (LinearMap.mulRight ℝ U).comp (D.comp A)
  have hEq : left = right := (compactRootBasis hR hp hi ha b).ext fun β ↦ by
    rw [compactRootBasis_apply]
    exact hroot β
  exact DFunLike.congr_fun hEq X

attribute [local instance] LieRing.ofAssociativeRing

set_option maxHeartbeats 1600000 in
/-- In the metaplectic case, the commutator of the prescribed action with
the root operator is half the difference of the two quarter adjoint actions.
In the involutive case, the prescribed action is invariant under the quarter
adjoint action and the root operator vanishes.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
theorem pseudosphericalLinearAction_quarter_bracket
    (b : (IsKilling.rootSystem a).Base)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ) (α : a.root) (X : k) :
    let D := pseudosphericalLinearAction hR hp hi ha b δ
    let Q := LieGroups.lieAdjointEquiv (I := IK) (γ α (Real.pi / 2))
    let m := prescribedRootElements hR α
    (m ^ 2 = 1 → D (compactRootVectors hR α) = 0 ∧ D (Q X) = D X) ∧
    (m ^ 2 = (preimageCover C M).z →
      ⁅D (compactRootVectors hR α), D X⁆ = (1 / 2 : ℂ) • (D (Q X) - D (Q.symm X))) := by
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  let Q := LieGroups.lieAdjointEquiv (I := IK) (γ α (Real.pi / 2))
  let m := prescribedRootElements hR α
  let U := pseudosphericalQuarterOperator δ m
  have hEquiv (Y : k) : U * D Y = D (Q Y) * U :=
    pseudosphericalLinearAction_quarter_equivariant hR hp hi ha b f hf hdf ρ hρ hρi
      hAcomm δ hg hps α Y
  have hD : D (compactRootVectors hR α) = pseudosphericalEndpointOperator δ m :=
    pseudosphericalLinearAction_apply_root hR hp hi ha b δ α
  refine ⟨?_, ?_⟩
  · intro hm
    have hinv : m⁻¹ = m := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hm)
    have h0 : pseudosphericalEndpointOperator δ m = 0 := by
      simp [pseudosphericalEndpointOperator, hinv]
    have hU : U = 1 := by simp [U, pseudosphericalQuarterOperator, h0]
    exact ⟨hD.trans h0, by simpa only [hU, one_mul, mul_one] using (hEquiv X).symm⟩
  · intro hm
    let z := (preimageCover C M).z
    have hz : δ z = -1 := by ext v; exact hg v
    have hS : δ m * δ m = -1 := by rw [← map_mul, ← pow_two, hm, hz]
    have hT := pseudosphericalEndpointOperator_eq_half_smul_of_square_eq_kernel δ m z hz hm
    have hU : U = 1 + δ m := by
      change pseudosphericalQuarterOperator δ m = _
      rw [pseudosphericalQuarterOperator, hT, smul_smul]
      norm_num
    have hp := hEquiv X
    have hn := hEquiv (Q.symm X)
    rw [hU] at hp
    rw [hU, Q.apply_symm_apply] at hn
    change ⁅D (compactRootVectors hR α), D X⁆ =
      (1 / 2 : ℂ) • (D (Q X) - D (Q.symm X))
    rw [hD, hT, smul_lie, Ring.lie_def]
    exact congrArg ((1 / 2 : ℂ) • ·) (sub_eq_commutator_of_quarter_intertwining _ _ _ _ hS hp hn)

end Langlands.RealCoveringGroups
