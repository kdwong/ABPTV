import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalBoundedRootBracket

/-!
# Compact brackets and quarter rotations in the simply laced case

The endpoint acts by Cartan parity on the compact root vectors. The
adjoint sine and cosine formula for equal-length roots then identifies
their compact brackets with the appropriate quarter action.

Home node: `unitary_shimura.petite_rank_two_relations`.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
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
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)

local notation "k" => GroupLieAlgebra IK K̃[C, θ]

omit [IsTopologicalGroup E] in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an even Cartan integer, the compact root vectors commute and the
quarter rotation fixes the second vector. For an odd Cartan integer, the
quarter rotation sends the second vector to the compact bracket, and the
square of the adjoint action of the first vector negates the second.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem compactRootBracket_and_doubleBracket_of_equal_rootLengths
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (F : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hlen : ∀ α β, F.rootLength α = F.rootLength β) (α β : a.root) :
    let Z := compactRootVectors hR α
    let Y := compactRootVectors hR β
    let q := γ α (Real.pi / 2)
    let p := (IsKilling.rootSystem a).pairingIn ℤ β α
    (Even p → ⁅Z, Y⁆ = 0 ∧ LieGroups.lieAdjoint (I := IK) q Y = Y) ∧
      (¬ Even p → ⁅Z, Y⁆ = LieGroups.lieAdjoint (I := IK) q Y ∧
        ⁅Z, ⁅Z, Y⁆⁆ = -Y) := by
  intro Z Y q p
  let j := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom j hi
  let : Finite j.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hd : Function.Injective d := injective_mfderiv_of_finite_ker j hi
  have hφ (i : a.root) := (hR.2.2.2.2.2 i).1
  have hZ : d Z = normalizedRootGenerator (φ α) :=
    (hR.2.2.2.2.2 α).2.1.mfderiv_rootCompactGenerator hi
  have hY : d Y = normalizedRootGenerator (φ β) :=
    (hR.2.2.2.2.2 β).2.1.mfderiv_rootCompactGenerator hi
  let ε : ℝ := if Even p then 1 else -1
  have hπ : LieGroups.lieAdjoint (I := IK) (γ α Real.pi) Y = ε • Y := by
    apply hd
    rw [show d (LieGroups.lieAdjoint (I := IK) (γ α Real.pi) Y) =
        LieGroups.lieAdjoint (I := IG) (j (γ α Real.pi)) (d Y) from
      LieGroups.homLieDifferential_adjoint j hi (γ α Real.pi) Y, map_smul, hY]
    change LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR α : E))
        (normalizedRootGenerator (φ β)) = ε • normalizedRootGenerator (φ β)
    exact normalizedRootGenerator_lieAdjoint_eq_smul_of_upper_root hR
      (prescribedRootElements hR α) β ε
      (lieAdjoint_prescribedRootElement_upper_eq_sign_of_isNotG2 hR hi ha ρ hρ hρi α β)
  have hmax (i : a.root) : F.rootLength i ≤ F.rootLength α := (hlen i α).le
  have hformula (t : ℝ) : LieGroups.lieAdjoint (I := IK) (γ α t) Y =
      Y + Real.sin t • ⁅Z, Y⁆ + (1 - Real.cos t) • ⁅Z, ⁅Z, Y⁆⁆ :=
    lieAdjoint_normalizedRotation_eq_of_rootLength_max hR hp hi ha ρ hρ hρi F α hmax Y t
  have htwo : (2 : ℝ) • ⁅Z, ⁅Z, Y⁆⁆ = ε • Y - Y := by
    have he := hformula Real.pi
    rw [hπ, Real.sin_pi, Real.cos_pi, zero_smul, add_zero,
      show (1 : ℝ) - -1 = 2 by norm_num] at he
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.symm)
  have hquarter : LieGroups.lieAdjoint (I := IK) q Y = Y + ⁅Z, Y⁆ + ⁅Z, ⁅Z, Y⁆⁆ := by
    simpa only [q, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, one_smul] using
      hformula (Real.pi / 2)
  constructor
  · intro he
    have hDouble : ⁅Z, ⁅Z, Y⁆⁆ = 0 := by
      rw [show ε = 1 by simp [ε, he], one_smul, sub_self] at htwo
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    let ϑ := mulAutDifferential θ hθ hθi
    have hRange : d.toLinearMap.range = (fixedLieSubalgebra ϑ).toSubmodule :=
      range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
    have hYfix : d Y ∈ fixedLieSubalgebra ϑ := by
      change d Y ∈ (fixedLieSubalgebra ϑ).toSubmodule
      rw [← hRange]
      exact ⟨Y, rfl⟩
    have hc := long_root_compact_adjoint_cubic a F α hmax ϑ ha φ
      (fun i ↦ (hφ i).2.1) (fun i ↦ (hφ i).2.2.2.1) (fun i ↦ (hφ i).2.2.2.2.2)
      ⟨d Y, hYfix⟩
    have hcubic : ⁅Z, ⁅Z, ⁅Z, Y⁆⁆⁆ = -⁅Z, Y⁆ := by
      apply hd
      simpa only [d.map_lie, map_neg, hZ] using hc
    rw [hDouble, lie_zero] at hcubic
    have hb : ⁅Z, Y⁆ = 0 := by simpa only [neg_eq_zero] using hcubic.symm
    exact ⟨hb, by rw [hquarter, hb, lie_zero, add_zero, add_zero]⟩
  · intro ho
    have hDouble : ⁅Z, ⁅Z, Y⁆⁆ = -Y := by
      apply smul_right_injective k (by norm_num : (2 : ℝ) ≠ 0)
      change (2 : ℝ) • ⁅Z, ⁅Z, Y⁆⁆ = (2 : ℝ) • (-Y)
      rw [htwo, show ε = -1 by simp [ε, ho], neg_one_smul, smul_neg, two_smul]
      abel
    refine ⟨?_, hDouble⟩
    rw [hquarter, hDouble]
    abel

omit [IsTopologicalGroup E] in
/-- The quarter rotation fixes the second compact root vector in the
commuting case, and otherwise sends it to the bracket.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem compactRootBracket_of_equal_rootLengths
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (F : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hlen : ∀ α β, F.rootLength α = F.rootLength β) (α β : a.root) :
    let Z := compactRootVectors hR α
    let Y := compactRootVectors hR β
    let q := γ α (Real.pi / 2)
    let p := (IsKilling.rootSystem a).pairingIn ℤ β α
    (Even p → ⁅Z, Y⁆ = 0 ∧ LieGroups.lieAdjoint (I := IK) q Y = Y) ∧
      (¬ Even p → ⁅Z, Y⁆ = LieGroups.lieAdjoint (I := IK) q Y) := by
  obtain ⟨he, ho⟩ := compactRootBracket_and_doubleBracket_of_equal_rootLengths
    hR hp hi ha ρ hρ hρi F hlen α β
  exact ⟨he, fun h ↦ (ho h).1⟩

end Langlands.RealCoveringGroups
