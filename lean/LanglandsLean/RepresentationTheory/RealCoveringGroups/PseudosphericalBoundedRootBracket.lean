import LanglandsLean.RepresentationTheory.RealCoveringGroups.BoundedRootCompactAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticRootLengths
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalLongRootBracket

/-! # The compact bracket comparison outside type G₂ -/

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

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)

variable [(IsKilling.rootSystem a).IsNotG2]

private theorem half_cubic_of_cubic_four {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (Z X : L) (hc : ⁅Z, ⁅Z, ⁅Z, X⁆⁆⁆ = -(4 : ℝ) • ⁅Z, X⁆) :
    let W := (1 / 2 : ℝ) • Z
    ⁅W, ⁅W, ⁅W, X⁆⁆⁆ = -⁅W, X⁆ := by
  dsimp only
  simp only [smul_lie, lie_smul, smul_smul, hc]
  norm_num

omit [IsTopologicalGroup E] [T2Space E] [FiniteDimensional ℝ EK]
  [BoundarylessManifold IK K̃[C, θ]] in
include hi ha ρ hρ hρi in
set_option backward.isDefEq.respectTransparency false in
/-- The actual projected endpoint acts on an upper root vector by the parity
of the Cartan integer outside type G₂.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem lieAdjoint_prescribedRootElement_upper_eq_sign_of_isNotG2 (α β : a.root) :
    LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR α : E)) (φ β sl2E) =
      (if Even ((IsKilling.rootSystem a).pairingIn ℤ β α) then (1 : ℝ) else -1) • φ β sl2E := by
  let P := IsKilling.rootSystem a
  let Z := normalizedRootGenerator (φ α)
  let v := φ β sl2E
  have hφ (j : a.root) := (hR.2.2.2.2.2 j).1
  have hweights := bounded_root_compact_adjoint_on_upper a (mulAutDifferential θ hθ hθi) ha
    φ (fun j ↦ (hφ j).2.1) (fun j ↦ (hφ j).2.2.2.1) (fun j ↦ (hφ j).2.2.2.2.2) α β
  change LieGroups.lieAdjoint (I := IG) (C.proj (γ α Real.pi : E)) v =
    (if Even (P.pairingIn ℤ β α) then (1 : ℝ) else -1) • v
  rw [normalizedRotation_project_eq_lieGroupExp hR hi]
  by_cases hk : Even (P.pairingIn ℤ β α)
  · have hc : ⁅Z, ⁅Z, ⁅Z, v⁆⁆⁆ = -(4 : ℝ) • ⁅Z, v⁆ := hweights.1 hk
    let W := (1 / 2 : ℝ) • Z
    have h := lieAdjoint_lieGroupExp_smul_eq_of_cubic ρ hρ hρi W v
      (half_cubic_of_cubic_four Z v hc) (2 * Real.pi)
    have hW : (2 * Real.pi) • W = Real.pi • Z := by
      dsimp [W]
      rw [smul_smul, show (2 * Real.pi) * (1 / 2) = Real.pi by ring]
    rw [hW] at h
    simpa only [if_pos hk, Real.sin_two_pi, Real.cos_two_pi, zero_smul, add_zero, sub_self,
      one_smul] using h
  · have h2 : ⁅Z, ⁅Z, v⁆⁆ = -v := hweights.2 hk
    have hc : ⁅Z, ⁅Z, ⁅Z, v⁆⁆⁆ = -⁅Z, v⁆ := by rw [h2, lie_neg]
    have h := lieAdjoint_lieGroupExp_smul_eq_of_cubic ρ hρ hρi Z v hc Real.pi
    change LieGroups.lieAdjoint (I := IG) (lieGroupExp (I := IG) (Real.pi • Z)) v = _
    rw [h, h2]
    simp only [if_neg hk, Real.sin_pi, Real.cos_pi, zero_smul, add_zero, neg_one_smul]
    module

include hp hi ha ρ hρ hρi in
/-- Conjugation of the actual lifted endpoints obeys the Cartan parity law
outside type G₂.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem prescribedRootElements_conj_eq_ite_even_of_isNotG2 (α β : a.root) :
    let m := prescribedRootElements hR
    m α * m β * (m α)⁻¹ =
      if Even ((IsKilling.rootSystem a).pairingIn ℤ β α) then m β else (m β)⁻¹ := by
  let P := IsKilling.rootSystem a
  let m := prescribedRootElements hR
  let s := if Even (P.pairingIn ℤ β α) then (1 : ℝ) else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hweight : LieGroups.lieAdjoint (I := IG) (C.proj (m α : E)) (φ β sl2E) =
      s • φ β sl2E := lieAdjoint_prescribedRootElement_upper_eq_sign_of_isNotG2 hR hi ha ρ hρ hρi α β
  have h := normalizedRootRotation_conj_of_upper_root_sign hR hp hi (m α) β s hs hweight Real.pi
  change m α * m β * (m α)⁻¹ = if Even (P.pairingIn ℤ β α) then m β else (m β)⁻¹
  by_cases hk : Even (P.pairingIn ℤ β α)
  · rw [if_pos hk]
    apply Subtype.ext
    change (m α : E) * (γ β Real.pi : E) * (m α : E)⁻¹ = (γ β Real.pi : E)
    simpa only [s, if_pos hk, if_true] using h
  · rw [if_neg hk]
    apply Subtype.ext
    change (m α : E) * (γ β Real.pi : E) * (m α : E)⁻¹ = (γ β Real.pi : E)⁻¹
    have hn : (-1 : ℝ) ≠ 1 := by norm_num
    simpa only [s, if_neg hk, if_neg hn, (hR.2.2.2.2.2 β).2.1.map_neg,
      Subgroup.coe_inv] using h

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

attribute [local instance] LieRing.ofAssociativeRing

local instance boundedRootBracketRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

variable (b : (IsKilling.rootSystem a).Base)
  (f : a.root → RealCoveringGroup.RealSL 2 →* G)
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
  (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
  (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
  (hps : IsPseudosphericalMType hR δ)

include ρ hρ hρi f hf hdf hAcomm hg hps in
set_option maxHeartbeats 1600000 in
/-- Outside type G₂, an involutive lifted endpoint gives the prescribed
bracket identity with every compact root generator.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem pseudosphericalLinearAction_map_lie_of_involutive_endpoint_of_isNotG2
    (α β : a.root) (hm : prescribedRootElements hR α ^ 2 = 1) :
    let D := pseudosphericalLinearAction hR hp hi ha b δ
    D ⁅compactRootVectors hR α, compactRootVectors hR β⁆ =
      ⁅D (compactRootVectors hR α), D (compactRootVectors hR β)⁆ := by
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  let Z := compactRootVectors hR α
  let X := compactRootVectors hR β
  let Y := ⁅Z, X⁆
  let t := Real.pi / 2
  let Q := LieGroups.lieAdjointEquiv (I := IK) (γ α t)
  have hquarter := pseudosphericalLinearAction_quarter_bracket hR hp hi ha b f hf hdf
    ρ hρ hρi hAcomm δ hg hps α
  have hD0 : D Z = 0 := ((hquarter X).1 hm).1
  have hInv (U : k) : D (Q U) = D U := ((hquarter U).1 hm).2
  change D Y = ⁅D Z, D X⁆
  rw [hD0, zero_lie]
  suffices hneg : D Y = -D Y by
    have hzero : (2 : ℝ) • D Y = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  have hproj (j : a.root) : d (compactRootVectors hR j) = normalizedRootGenerator (φ j) :=
    (hR.2.2.2.2.2 j).2.1.mfderiv_rootCompactGenerator hi
  have hZ : d Z = normalizedRootGenerator (φ α) := hproj α
  have hX : d X = normalizedRootGenerator (φ β) := hproj β
  have hφ (j : a.root) := (hR.2.2.2.2.2 j).1
  have hweights := bounded_root_compact_adjoint_on_generator a (mulAutDifferential θ hθ hθi) ha
    φ (fun j ↦ (hφ j).2.1) (fun j ↦ (hφ j).2.2.2.1) (fun j ↦ (hφ j).2.2.2.2.2) α β
  by_cases hk : Even ((IsKilling.rootSystem a).pairingIn ℤ β α)
  · have h4 : ⁅Z, ⁅Z, Y⁆⁆ = -(4 : ℝ) • Y := by
      apply hdi
      simpa only [Y, d.map_lie, map_smul, hZ, hX, LieAlgebra.ad_apply] using hweights.1 hk
    let W := (1 / 2 : ℝ) • Z
    have hW2 : ⁅W, ⁅W, Y⁆⁆ = -Y := by
      dsimp only [W]
      simp only [smul_lie, lie_smul, smul_smul, h4]
      norm_num
    have hc : ⁅W, ⁅W, ⁅W, Y⁆⁆⁆ = -⁅W, Y⁆ := by rw [hW2, lie_neg]
    have hr := lieAdjoint_normalizedRotation_eq_of_scaled_cubic hR hi ρ hρ hρi
      α (1 / 2) Y hc Real.pi
    change LieGroups.lieAdjoint (I := IK) (γ α (Real.pi * (1 / 2))) Y =
      Y + Real.sin Real.pi • ⁅W, Y⁆ + (1 - Real.cos Real.pi) • ⁅W, ⁅W, Y⁆⁆ at hr
    have hQ : Q Y = -Y := by
      change LieGroups.lieAdjoint (I := IK) (γ α t) Y = -Y
      rw [show t = Real.pi * (1 / 2) by dsimp [t]; ring, hr, hW2]
      simp only [Real.sin_pi, Real.cos_pi, zero_smul, add_zero]
      module
    have hv := hInv Y
    rw [hQ, map_neg] at hv
    exact hv.symm
  · have h2 : ⁅Z, ⁅Z, X⁆⁆ = -X := by
      apply hdi
      simpa only [d.map_lie, map_neg, hZ, hX, LieAlgebra.ad_apply] using hweights.2 hk
    have hc : ⁅Z, ⁅Z, ⁅Z, X⁆⁆⁆ = -⁅Z, X⁆ := by rw [h2, lie_neg]
    have hAd (u : ℝ) :
        LieGroups.lieAdjoint (I := IK) (γ α u) X =
          X + Real.sin u • Y + (1 - Real.cos u) • ⁅Z, ⁅Z, X⁆⁆ := by
      simpa only [one_smul, mul_one] using
        lieAdjoint_normalizedRotation_eq_of_scaled_cubic hR hi ρ hρ hρi α 1 X
          (by simpa only [one_smul] using hc) u
    have hQ : Q X = Y := by
      change LieGroups.lieAdjoint (I := IK) (γ α t) X = Y
      rw [hAd t, h2]
      simp only [t, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, one_smul]
      module
    have hQm : Q.symm X = -Y := by
      have hγ := (hR.2.2.2.2.2 α).2.1
      change (LieGroups.lieAdjointEquiv (I := IK) (γ α t)).symm X = -Y
      rw [← LieGroups.lieAdjointEquiv_inv, ← hγ.map_neg t, LieGroups.lieAdjointEquiv_apply,
        hAd (-t), h2]
      simp only [t, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
        neg_one_smul, sub_zero, one_smul]
      module
    have hInvQm := hInv (Q.symm X)
    rw [Q.apply_symm_apply] at hInvQm
    simpa only [hQ, hQm, map_neg] using (hInv X).trans hInvQm

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hg hps in
/-- Outside type G₂, the prescribed endpoint action extends to a Lie algebra
homomorphism on the actual compact Lie algebra.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem exists_lieHom_agreeing_with_endpoints_of_isNotG2
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ) :
    ∃ D : k →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α,
      D (compactRootVectors hR α) =
        pseudosphericalEndpointOperator δ (prescribedRootElements hR α) := by
  classical
  apply (exists_lieHom_agreeing_with_endpoints_iff hR hp hi ha b δ).mpr
  intro α β
  by_cases hmax : ∀ j, Pform.rootLength j ≤ Pform.rootLength (α : a.root)
  · have h := pseudosphericalLinearAction_map_lie_of_rootLength_max hR hp hi ha ρ hρ hρi
      b f hf hdf hAcomm δ hg hps Pform α hmax (compactRootVectors hR β)
    simpa only [pseudosphericalLinearAction_apply_root] using h
  · obtain ⟨j, hj⟩ := not_forall.mp hmax
    have hs : prescribedRootElements hR α ^ 2 = 1 :=
      endpoint_sq_eq_one_of_short (IsKilling.rootSystem a) Pform (prescribedRootElements hR)
        (fun i j ↦ prescribedRootElements_conj_eq_ite_even_of_isNotG2 hR hp hi ha ρ hρ hρi j i)
        α ⟨j, lt_of_not_ge hj⟩
    have h := pseudosphericalLinearAction_map_lie_of_involutive_endpoint_of_isNotG2
      hR hp hi ha ρ hρ hρi b f hf hdf hAcomm δ hg hps α β hs
    simpa only [pseudosphericalLinearAction_apply_root] using h

variable [IK.Boundaryless] [ConnectedSpace K̃[C, θ]] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hps in
set_option maxHeartbeats 1600000 in
/-- Outside type G₂, every pseudospherical Cartan type has a unique smooth
irreducible pseudospherical compact extension under the stated fundamental-group
and Cartan generation hypotheses.

Blueprint: unitary_shimura.bounded_root_compact_adjoint
-/
theorem existsUnique_pseudospherical_compact_extension_of_isNotG2
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    {ι : Type*} [Fintype ι] (β : ι → a.root)
    (hβ : Pairwise fun i j ↦ (IsKilling.rootSystem a).IsStronglyOrthogonal (β i) (β j))
    (hπ : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(Subgroup.closure (Set.range fun u : ι × ℝ ↦ γ (β u.1) u.2)), K̃[C, θ])) 1))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤) :
    ∃! μ : Representation ℂ K̃[C, θ] V,
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) hV μ,
        μ.comp (coveredCartanInclusion hR) = δ ∧ Representation.IsIrreducible μ ∧
        HasRepresentationLevelAtMost hV μ hμ (compactRootVectors hR) (1 / 2) := by
  apply existsUnique_pseudospherical_compact_extension_of_infinitesimal_action
    hR f hf hdf hp hi ha ρ hρ hρi hAcomm b hV e δ hps ?_ β hβ hπ hM
  intro hgen
  obtain ⟨D, hD⟩ := exists_lieHom_agreeing_with_endpoints_of_isNotG2
    hR hp hi ha ρ hρ hρi b f hf hdf hAcomm δ hgen hps Pform
  exact ⟨D, fun α _ ↦ hD α⟩

end Langlands.RealCoveringGroups
