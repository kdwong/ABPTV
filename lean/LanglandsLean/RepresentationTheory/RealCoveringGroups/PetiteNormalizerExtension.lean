import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCompactLinearAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteIntegratedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTensorRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalBoundedRootBracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorIrreducibility

/-! # Petite extension of the normalizer tensor representation -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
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
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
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

variable [IsKilling ℝ (GroupLieAlgebra IG G)] [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)

open RootPairing

local notation "Kₜ" => K̃[C, θ]
local notation "Q" => IsKilling.rootSystem a
local notation "𝔨" => GroupLieAlgebra IK Kₜ

variable {V F : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F]
  [Module ℝ F] [IsScalarTower ℝ ℂ F]

local instance : Module ℝ (V ⊗[ℂ] F) := Module.restrictScalars ℝ ℂ _
local instance : IsScalarTower ℝ ℂ (V ⊗[ℂ] F) := IsScalarTower.restrictScalars ℝ ℂ _
local instance : Algebra ℝ (Module.End ℂ (V ⊗[ℂ] F)) := Algebra.compHom _ Complex.ofRealHom

include hR in
omit [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)] [IK.Boundaryless]
  [ConnectedSpace Kₜ] [Module.Finite ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F] in
set_option backward.isDefEq.respectTransparency false in
/-- On a genuine representation, two half-rotation operators
anticommute at an odd Cartan integer when the square of the second
half rotation is the covering involution.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem genuine_halfRotations_anticommute_of_odd_pairingIn
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (μ : Representation ℂ Kₜ F) (hμ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ)
    (α β : a.root) (hZ : γ β (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (h : ¬ Even ((Q).pairingIn ℤ β α)) :
    μ (γ α Real.pi) * μ (γ β Real.pi) = -(μ (γ β Real.pi) * μ (γ α Real.pi)) := by
  let A := μ (γ α Real.pi)
  let D := μ (γ β Real.pi)
  have hD : D * D = -1 := by
    have hadd := (hR.2.2.2.2.2 β).2.1.2.2.1
    change μ (γ β Real.pi) * μ (γ β Real.pi) = -1
    rw [← map_mul, ← hadd, ← two_mul, hZ]
    exact LinearMap.ext hμ
  have hright : D * μ (γ β Real.pi)⁻¹ = 1 := by
    change μ (γ β Real.pi) * μ (γ β Real.pi)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have hInv : μ (γ β Real.pi)⁻¹ = -D := by
    calc
      _ = (-D) * (D * μ (γ β Real.pi)⁻¹) := by
        rw [← mul_assoc, neg_mul, hD, neg_neg, one_mul]
      _ = -D := by rw [hright, mul_one]
  have hc := prescribedRootElements_conj_eq_ite_even_of_isNotG2 hR hp hi ha ρ hρ hρi α β
  dsimp only at hc
  rw [if_neg h] at hc
  have hjm (i : a.root) : coveredCartanInclusion hR (prescribedRootElements hR i) = γ i Real.pi :=
    Subtype.ext rfl
  have hc' : A * D * μ (γ α Real.pi)⁻¹ = μ (γ β Real.pi)⁻¹ := by
    simpa only [map_mul, MonoidHom.comp_apply, A, D, hjm, map_inv] using
      congrArg (μ.comp (coveredCartanInclusion hR)) hc
  rw [hInv] at hc'
  have hh := congrArg (fun u : Module.End ℂ F ↦ u * A) hc'
  rw [mul_assoc (A * D), show μ (γ α Real.pi)⁻¹ * A = 1 by
    change μ (γ α Real.pi)⁻¹ * μ (γ α Real.pi) = 1
    rw [← map_mul, inv_mul_cancel, map_one], mul_one, neg_mul] at hh
  exact hh

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the normalized simply laced compact cover, the tensor representation
with a petite Weyl factor extends uniquely with level at most two, given the
identification of the normalizer quotient and the generating quarter rotations.

Blueprint: unitary_shimura.petite_integrated_rotations
-/
theorem existsUnique_petite_normalizerTensor_extension
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    {N : Type*} [Group N] (M₀ : Subgroup N) [M₀.Normal]
    (j : N →* Kₜ) (hj : Function.Injective j)
    (q : a.root → N) (hq : ∀ α, j (q α) = γ α (Real.pi / 2))
    (hgen : Subgroup.closure (Set.range q) = ⊤)
    (w : N ⧸ M₀ ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (σ : Representation ℂ (Q).weylGroup V) (hσ : IsPetiteWeylRepresentation Q b σ)
    (μ₀ : Representation ℂ Kₜ F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ F) μ₀)
    (hg₀ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₀)
    (hlev₀ : HasRepresentationLevelAtMost _ μ₀ hμ₀ (compactRootVectors hR) (1 / 2)) :
    let τ := normalizerTensorRepresentation M₀ (μ₀.comp j) (σ.comp w.toMonoidHom)
    ∃! μ : Representation ℂ Kₜ (V ⊗[ℂ] F),
      ∃ hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
        μ.comp j = τ ∧ (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ ∧
          HasRepresentationLevelAtMost _ μ hμ (compactRootVectors hR) 2 := by
  classical
  intro τ
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  let p := C.proj.comp (Kₜ).subtype
  let C₀ := preimageCover C (cartanFixedSubgroup θ)
  let Z := compactRootVectors hR
  have hγ (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have h₀ (α : a.root) := (hγ α).2.1
  have hadd (α : a.root) := (hγ α).2.2.1
  have hperiod (α : a.root) : γ α (4 * Real.pi) = 1 :=
    IsNormalizedRootRotation.four_pi_of_integrates C hp (cartanFixedSubgroup θ)
      (hγ α) hi (f α) (hf α) (hdf α)
  have hqsq (α : a.root) : j (q α ^ 2) = γ α Real.pi := by
    rw [map_pow, hq, pow_two, ← hadd, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  have hq4 (α : a.root) : j (q α ^ 4) = C₀.z := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, map_pow, hqsq, pow_two, ← hadd,
      ← two_mul, hZ]
  let s (α : a.root) := σ (weylGroup.ofIdx Q α)
  let A₀ (α : a.root) := μ₀ (γ α Real.pi)
  let A (α : a.root) := (A₀ α).lTensor V
  let S (α : a.root) := (s α).rTensor F
  have hA₀ (α : a.root) : A₀ α * A₀ α = -1 := by
    change μ₀ (γ α Real.pi) * μ₀ (γ α Real.pi) = -1
    rw [← map_mul, ← hadd, ← two_mul, hZ]
    exact LinearMap.ext hg₀
  have hA (α : a.root) : A α * A α = -1 := by
    change (A₀ α).lTensor V * (A₀ α).lTensor V = -1
    have h1 : (1 : Module.End ℂ F).lTensor V = 1 := LinearMap.lTensor_id V F
    rw [← LinearMap.lTensor_mul, hA₀, ← neg_one_smul ℂ (1 : Module.End ℂ F),
      LinearMap.lTensor_smul, h1]
    exact neg_one_smul ℂ (1 : Module.End ℂ (V ⊗[ℂ] F))
  have hS (α : a.root) : S α * S α = 1 := by
    change (s α).rTensor F * (s α).rTensor F = 1
    have h1 : (1 : Module.End ℂ V).rTensor F = 1 := LinearMap.rTensor_id F V
    rw [← LinearMap.rTensor_mul, show s α * s α = 1 by
      dsimp [s]; rw [← map_mul, weylGroup.ofIdx_mul_self, map_one], h1]
  have hAS (α : a.root) : Commute (A α) (S α) := by
    show A α * S α = S α * A α
    apply TensorProduct.ext'
    intro v u
    simp only [A, S, Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  have hτ (α : a.root) : τ (q α) = ((Real.sqrt 2 : ℂ) / 2) • (S α * (1 + A α)) := by
    have h := normalizerTensor_quarter_of_sq_eq_neg_one M₀ j (σ.comp w.toMonoidHom)
      _ μ₀ hμ₀ (γ α) (hγ α).1 (h₀ α) (hadd α) (hperiod α) (hlev₀.2 α) (hA₀ α)
      (q α) (hq α)
    simpa only [τ, S, A, A₀, s, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw] using h
  have hτg (α : a.root) : τ (q α ^ 4) = -1 := by
    have hqM : (QuotientGroup.mk (q α ^ 4) : N ⧸ M₀) = 1 := by
      apply w.injective
      change w ((QuotientGroup.mk' M₀) (q α ^ 4)) = w 1
      rw [map_pow, map_pow, QuotientGroup.coe_mk', hw, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        show weylGroup.ofIdx Q α ^ 2 = 1 by rw [pow_two, weylGroup.ofIdx_mul_self], one_pow, map_one]
    apply TensorProduct.ext'
    intro v u
    change ((σ.comp w.toMonoidHom) (QuotientGroup.mk (q α ^ 4)) v) ⊗ₜ[ℂ]
      (μ₀ (j (q α ^ 4)) u) = -(v ⊗ₜ[ℂ] u)
    rw [hqM, map_one, hq4, Module.End.one_apply, hg₀, TensorProduct.tmul_neg]
  let U (α : a.root) := τ.asGroupHom (q α)
  let X (α : a.root) := A α * (S α - (1 / 2 : ℂ) • 1)
  have hX (α : a.root) : petiteQuarterDifferentialOperator (U α) = X α :=
    petite_quarter_expression_of_tensor_factors (A α) (S α) (U α)
      (hA α) (hS α) (hAS α) (hτ α)
  have hlen' (α β : a.root) :
      form.form ((Q).root α) ((Q).root α) = form.form ((Q).root β) ((Q).root β) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen α β]
  have hOdd (α β : a.root) (h : ¬ Even ((Q).pairingIn ℤ β α)) :
      ⁅X α, X β⁆ = (U α : Module.End ℂ (V ⊗[ℂ] F)) * X β *
        (↑(U α)⁻¹ : Module.End ℂ (V ⊗[ℂ] F)) := by
    have hab : A₀ α * A₀ β = -(A₀ β * A₀ α) :=
      genuine_halfRotations_anticommute_of_odd_pairingIn hR hp hi ha ρ hρ hρi μ₀ hg₀ α β (hZ β) h
    exact petite_tensor_bracket_eq_quarter_conjugation Q form.toInvariantForm hlen' b σ hσ
      α β h (A₀ α) (A₀ β) (hA₀ α) hab (U α) (hτ α)
  let N₀ := j.range
  let q₀ (α : a.root) : N₀ := ⟨j (q α), ⟨q α, rfl⟩⟩
  let eN := MonoidHom.ofInjective hj
  let τ₀ := τ.asGroupHom.comp eN.symm.toMonoidHom
  have hτ₀ (α : a.root) : τ₀ (q₀ α) = U α :=
    congrArg τ.asGroupHom (eN.symm_apply_apply (q α))
  obtain ⟨D, hD⟩ := exists_lieHom_agreeing_with_petiteQuarters hR hp hi ha b f hf hdf
    ρ hρ hρi form hlen N₀ q₀ hq τ₀
    (fun α ↦ by rw [hτ₀]; exact (map_pow τ (q α) 4).symm.trans (hτg α))
    (fun α β h ↦ by
      dsimp only
      rw [hτ₀, hτ₀, hX, hX]
      exact hOdd α β h)
  have hD' (α : a.root) : D (Z α) = X α := (hD α).trans (by
    dsimp only
    rw [hτ₀, hX])
  obtain ⟨I, hI, hcent⟩ := exists_selfCentralizing_compactRootVectors_of_stronglyOrthogonal_roots
    hR hp hi ha
  let β : (↑I : Set a.root) → a.root := Subtype.val
  have hβ : Pairwise fun i j ↦ (Q).IsStronglyOrthogonal (β i) (β j) :=
    fun i j hij ↦ hI i.property j.property (fun he ↦ hij (Subtype.ext he))
  have hRng : Set.range (Z ∘ β) = Z '' (↑I : Set a.root) := by
    ext Y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hcen (Y : 𝔨) : (∀ i, ⁅Z (β i), Y⁆ = 0) ↔
      Y ∈ Submodule.span ℝ (Set.range (Z ∘ β)) := by
    rw [hRng, ← hcent Y]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  have hfi (i : (↑I : Set a.root)) :
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f (β i)) 1) := by
    intro x y hxy
    apply sl2TangentLieEquiv.injective
    apply sl2Hom_injective_of_ne_zero (φ (β i)) (hR.2.2.2.2.2 (β i)).1.2.1
    exact (hdf (β i) x).symm.trans (hxy.trans (hdf (β i) y))
  have hComm (i j : (↑I : Set a.root)) (hij : i ≠ j) :=
    normalizedRootRotations_commute_of_stronglyOrthogonal hR f hf hdf hp ha ρ hρ hρi (hβ hij)
  let : Finite p.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  let : Finite ρ.ker := by rw [ρ.ker_eq_bot_iff.mpr hρi]; infer_instance
  have hfix (Y : 𝔨) : mulAutDifferential θ hθ hθi (LieGroups.homLieDifferential p Y) =
      LieGroups.homLieDifferential (I := IK) (J := IG) p Y := by
    apply (mem_fixedLieSubalgebra _ _).mp
    change LieGroups.homLieDifferential (I := IK) (J := IG) p Y ∈
      (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule
    rw [← range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi]
    exact ⟨Y, rfl⟩
  obtain ⟨μ, hμ, hres, _, hlev⟩ := exists_petite_extension_of_lieHom_and_cartan_fixed_rotations
    inferInstance (Module.finBasis ℂ (V ⊗[ℂ] F)).equivFun D γ (fun i ↦ (hγ i).1)
    h₀ hadd hperiod j hj τ q hq hgen A S hA hS hAS hD' hτ β p (f ∘ β) (fun i ↦ hf (β i))
    hfi (fun i ↦ congrFun ((hγ (β i)).project_eq_map_sl2Rotation hi _ (hf _) (hdf _)))
    (fun i j hij ↦ (hComm i j hij).1) (fun i j hij s t ↦ (hComm j i hij).2 t s)
    hi (injective_mfderiv_of_finite_ker p hi) _ hCartan hfix ρ hρ
    (injective_mfderiv_of_finite_ker ρ hρ) hcen
  have hgμ : C₀.IsGenuine μ := by
    have : Nontrivial (Module.Dual ℝ a) := RootPairing.IsIrreducible.nontrivial Q
    have hne : Nonempty a.root := by
      by_contra h
      let : IsEmpty a.root := not_nonempty_iff.mp h
      have he := RootPairing.IsRootSystem.span_root_eq_top (P := Q)
      rw [Set.range_eq_empty, Submodule.span_empty] at he
      exact bot_ne_top he
    obtain ⟨α⟩ := hne
    have h := DFunLike.congr_fun hres (q α ^ 4)
    change μ (j (q α ^ 4)) = τ (q α ^ 4) at h
    rw [hq4, hτg] at h
    intro v
    rw [h]
    rfl
  refine ⟨μ, ⟨hμ, hres, hgμ, by exact ⟨by norm_num, hlev⟩⟩, ?_⟩
  rintro ν ⟨hν, hνres, hνg, hνlev⟩
  have hgen' : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ γ p.1 p.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hi ha]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have he := eqOn_subgroup_closure_of_genuine_petite_quarter_rotations
    inferInstance ν μ hν hμ γ (fun i ↦ (hγ i).1) h₀ hadd hperiod
    (fun i ↦ by rw [hZ]; exact LinearMap.ext hνg)
    (fun i ↦ by rw [hZ]; exact LinearMap.ext hgμ) hνlev.2 hlev (fun α ↦ by
      rw [← hq]
      exact DFunLike.congr_fun (hνres.trans hres.symm) (q α))
  exact DFunLike.ext _ _ (fun k ↦ he (hgen'.symm ▸ Subgroup.mem_top k))

end Langlands.RealCoveringGroups
