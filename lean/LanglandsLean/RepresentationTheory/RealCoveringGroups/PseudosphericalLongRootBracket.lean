import LanglandsLean.RepresentationTheory.RealCoveringGroups.LongRootCompactAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterEquivariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations

/-! # The bracket comparison for roots of maximal length -/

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

omit [IsTopologicalGroup E] [T2Space E]
  [FiniteDimensional ℝ EK] [BoundarylessManifold IK K̃[C, θ]]
  [IsKilling ℝ (GroupLieAlgebra IG G)] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] in
include hR hi in
/-- The projected normalized rotation is the exponential of its projected
infinitesimal generator.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem normalizedRotation_project_eq_lieGroupExp (α : a.root) (t : ℝ) :
    C.proj (γ α t : E) = lieGroupExp (I := IG) (t • normalizedRootGenerator (φ α)) := by
  let i := C.proj.comp (K̃[C, θ]).subtype
  have hγ := (hR.2.2.2.2.2 α).2.1
  have hc : ContMDiff 𝓘(ℝ, ℝ) IG ∞ (fun s ↦ i (γ α s)) := hi.comp hγ.1
  have h0 : i (γ α 0) = 1 := by rw [hγ.2.1, map_one]
  have hadd (s u : ℝ) : i (γ α (s + u)) = i (γ α s) * i (γ α u) := by
    rw [hγ.2.2.1, map_mul]
  have he := oneParameter_eq_lieGroupExp hc h0 hadd t
  exact he.trans (congrArg (fun Y : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • Y))
    hγ.2.2.2)

omit [IsTopologicalGroup E] in
include hi ρ hρ hρi in
set_option backward.isDefEq.respectTransparency false in
/-- The sine and cosine formula transfers to the lifted rotation on every
compact tangent vector on which the scaled adjoint satisfies the cubic identity.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem lieAdjoint_normalizedRotation_eq_of_scaled_cubic
    (α : a.root) (c : ℝ) (X : k)
    (hCub : let Z := c • compactRootVectors hR α
            ⁅Z, ⁅Z, ⁅Z, X⁆⁆⁆ = -⁅Z, X⁆) (t : ℝ) :
    let Z := c • compactRootVectors hR α
    LieGroups.lieAdjoint (I := IK) (γ α (t * c)) X =
      X + Real.sin t • ⁅Z, X⁆ + (1 - Real.cos t) • ⁅Z, ⁅Z, X⁆⁆ := by
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  let Z := c • compactRootVectors hR α
  let W := d Z
  have hZ : d (compactRootVectors hR α) = normalizedRootGenerator (φ α) :=
    (hR.2.2.2.2.2 α).2.1.mfderiv_rootCompactGenerator hi
  have hproj : i (γ α (t * c)) = lieGroupExp (I := IG) (t • W) := by
    change C.proj (γ α (t * c) : E) = _
    rw [normalizedRotation_project_eq_lieGroupExp hR hi]
    change lieGroupExp (I := IG) ((t * c) • normalizedRootGenerator (φ α)) =
      lieGroupExp (I := IG) (t • d (c • compactRootVectors hR α))
    rw [map_smul, hZ, smul_smul]
  have hC : ⁅W, ⁅W, ⁅W, d X⁆⁆⁆ = -⁅W, d X⁆ := by
    simpa only [d.map_lie, map_neg] using congrArg d hCub
  apply hdi
  calc
    d (LieGroups.lieAdjoint (I := IK) (γ α (t * c)) X) =
        LieGroups.lieAdjoint (I := IG) (i (γ α (t * c))) (d X) :=
      LieGroups.homLieDifferential_adjoint i hi (γ α (t * c)) X
    _ = d X + Real.sin t • ⁅W, d X⁆ + (1 - Real.cos t) • ⁅W, ⁅W, d X⁆⁆ := by
      rw [hproj]
      exact lieAdjoint_lieGroupExp_smul_eq_of_cubic ρ hρ hρi W (d X) hC t
    _ = _ := by simp only [map_add, map_smul, d.map_lie, W, Z]

omit [IsTopologicalGroup E] in
include hp hi ha ρ hρ hρi in
set_option backward.isDefEq.respectTransparency false in
/-- The actual adjoint action of a lifted rotation of a root of maximal
length obeys the sine and cosine formula on the compact Lie algebra.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem lieAdjoint_normalizedRotation_eq_of_rootLength_max
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ) (α : a.root)
    (hmax : ∀ β, Pform.rootLength β ≤ Pform.rootLength α) (X : k) (t : ℝ) :
    let Z := compactRootVectors hR α
    LieGroups.lieAdjoint (I := IK) (γ α t) X =
      X + Real.sin t • ⁅Z, X⁆ + (1 - Real.cos t) • ⁅Z, ⁅Z, X⁆⁆ := by
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  let Z := normalizedRootGenerator (φ α)
  have hZ : d (compactRootVectors hR α) = Z :=
    (hR.2.2.2.2.2 α).2.1.mfderiv_rootCompactGenerator hi
  let ϑ := mulAutDifferential θ hθ hθi
  have hRange : d.toLinearMap.range = (fixedLieSubalgebra ϑ).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  have hX : d X ∈ fixedLieSubalgebra ϑ := by
    change d X ∈ (fixedLieSubalgebra ϑ).toSubmodule
    rw [← hRange]
    exact ⟨X, rfl⟩
  have hφ (β : a.root) := (hR.2.2.2.2.2 β).1
  have hCub : ⁅Z, ⁅Z, ⁅Z, d X⁆⁆⁆ = -⁅Z, d X⁆ :=
    long_root_compact_adjoint_cubic a Pform α hmax ϑ ha φ
      (fun β ↦ (hφ β).2.1) (fun β ↦ (hφ β).2.2.2.1) (fun β ↦ (hφ β).2.2.2.2.2)
      ⟨d X, hX⟩
  have hcompact : ⁅compactRootVectors hR α, ⁅compactRootVectors hR α,
      ⁅compactRootVectors hR α, X⁆⁆⁆ = -⁅compactRootVectors hR α, X⁆ := by
    apply hdi
    simpa only [d.map_lie, hZ, map_neg] using hCub
  simpa only [one_smul, mul_one] using
    lieAdjoint_normalizedRotation_eq_of_scaled_cubic hR hi ρ hρ hρi α 1 X
      (by simpa only [one_smul] using hcompact) t

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

attribute [local instance] LieRing.ofAssociativeRing

local instance longRootBracketRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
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
/-- The prescribed linear action preserves the bracket with the compact
generator of any root of maximal length.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem pseudosphericalLinearAction_map_lie_of_rootLength_max
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ) (α : a.root)
    (hmax : ∀ β, Pform.rootLength β ≤ Pform.rootLength α) (X : k) :
    let D := pseudosphericalLinearAction hR hp hi ha b δ
    let Z := compactRootVectors hR α
    D ⁅Z, X⁆ = ⁅D Z, D X⁆ := by
  let D := pseudosphericalLinearAction hR hp hi ha b δ
  let Z := compactRootVectors hR α
  let t := Real.pi / 2
  let Q := LieGroups.lieAdjointEquiv (I := IK) (γ α t)
  have hγ := (hR.2.2.2.2.2 α).2.1
  have hQm : Q.symm X = LieGroups.lieAdjoint (I := IK) (γ α (-t)) X := by
    change (LieGroups.lieAdjointEquiv (I := IK) (γ α t)).symm X = _
    rw [← LieGroups.lieAdjointEquiv_inv, hγ.map_neg, LieGroups.lieAdjointEquiv_apply]
  have hAd := lieAdjoint_normalizedRotation_eq_of_rootLength_max hR hp hi ha ρ hρ hρi Pform α hmax X
  have hQ : Q X - Q.symm X = (2 : ℝ) • ⁅Z, X⁆ := by
    rw [hQm]
    change LieGroups.lieAdjoint (I := IK) (γ α t) X -
      LieGroups.lieAdjoint (I := IK) (γ α (-t)) X = _
    rw [hAd t, hAd (-t)]
    simp only [t, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
      one_smul, neg_one_smul, sub_zero]
    module
  have hquarter := pseudosphericalLinearAction_quarter_bracket hR hp hi ha b f hf hdf ρ hρ hρi
    hAcomm δ hg hps α
  change D ⁅Z, X⁆ = ⁅D Z, D X⁆
  rcases prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α) with h | h
  · obtain ⟨hZ, hDX⟩ := (hquarter X).1 h
    change D Z = 0 at hZ
    change D (Q X) = D X at hDX
    have hDN := ((hquarter (Q.symm X)).1 h).2
    change D (Q (Q.symm X)) = D (Q.symm X) at hDN
    rw [Q.apply_symm_apply] at hDN
    have hzero : D (Q X - Q.symm X) = 0 := by rw [map_sub, hDX, ← hDN, sub_self]
    rw [hQ, map_smul] at hzero
    have hD : D ⁅Z, X⁆ = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [hD, hZ, zero_lie]
  · have hb := (hquarter X).2 h
    change ⁅D Z, D X⁆ = (1 / 2 : ℂ) • (D (Q X) - D (Q.symm X)) at hb
    rw [← map_sub, hQ, map_smul, two_smul ℝ, ← two_smul ℂ, smul_smul] at hb
    have hs : (1 / 2 : ℂ) * 2 = 1 := by norm_num
    rw [hs, one_smul] at hb
    exact hb.symm

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hg hps in
/-- If all roots have the same length, the prescribed endpoint action
extends to a Lie algebra homomorphism on the actual compact Lie algebra.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem exists_lieHom_agreeing_with_endpoints_of_rootLength_constant
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hlen : ∀ α β, Pform.rootLength α = Pform.rootLength β) :
    ∃ D : k →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ α,
      D (compactRootVectors hR α) =
        pseudosphericalEndpointOperator δ (prescribedRootElements hR α) := by
  apply (exists_lieHom_agreeing_with_endpoints_iff hR hp hi ha b δ).mpr
  intro α β
  have h := pseudosphericalLinearAction_map_lie_of_rootLength_max hR hp hi ha ρ hρ hρi
    b f hf hdf hAcomm δ hg hps Pform α (fun j ↦ (hlen j α).le) (compactRootVectors hR β)
  simpa only [pseudosphericalLinearAction_apply_root] using h

variable [IK.Boundaryless] [ConnectedSpace K̃[C, θ]] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

include hp hi ha ρ hρ hρi b f hf hdf hAcomm hps in
set_option maxHeartbeats 1600000 in
/-- For roots of one length, every pseudospherical Cartan type has a unique
smooth irreducible pseudospherical compact extension under the stated
fundamental-group and Cartan generation hypotheses.

Blueprint: unitary_shimura.long_root_compact_adjoint
-/
theorem existsUnique_pseudospherical_compact_extension_of_rootLength_constant
    (Pform : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (hlen : ∀ α β, Pform.rootLength α = Pform.rootLength β)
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
  obtain ⟨D, hD⟩ := exists_lieHom_agreeing_with_endpoints_of_rootLength_constant
    hR hp hi ha ρ hρ hρi b f hf hdf hAcomm δ hgen hps Pform hlen
  exact ⟨D, fun α _ ↦ hD α⟩

end Langlands.RealCoveringGroups
