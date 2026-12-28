import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSimplyLacedRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerExtension
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents

/-! # Restriction of genuine petite compact types -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open RootPairing

variable {ι M N V : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
  [FiniteDimensional ℝ M]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- For a pair of involutions satisfying the length-three braid relation,
the simultaneous negative eigenspace is nonzero on a finite-dimensional
space precisely when it is nonzero on the dual space.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem containsRootPairSign_dual_iff_of_braid
    (σ : Representation ℂ P.weylGroup V) (i j : ι)
    (hb : weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j) :
    ContainsRootPairSign P σ.dual i j ↔ ContainsRootPairSign P σ i j := by
  let u := weylGroup.ofIdx P i
  let v := weylGroup.ofIdx P j
  let s := σ u
  let t := σ v
  have hs : s * s = 1 := by
    change σ u * σ u = 1
    rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have ht : t * t = 1 := by
    change σ v * σ v = 1
    rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have hst : s * t * s = t * s * t := by
    simpa only [map_mul, s, t, u, v] using congrArg σ hb
  have hu : σ.dual u = s.dualMap := by
    rw [Representation.dual_apply, weylGroup.ofIdx_inv_eq]
    rfl
  have hv : σ.dual v = t.dualMap := by
    rw [Representation.dual_apply, weylGroup.ofIdx_inv_eq]
    rfl
  have hs' : σ.dual u * σ.dual u = 1 := by rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have ht' : σ.dual v * σ.dual v = 1 := by rw [← map_mul, weylGroup.ofIdx_mul_self, map_one]
  have hst' : σ.dual u * σ.dual v * σ.dual u = σ.dual v * σ.dual u * σ.dual v := by
    simpa only [map_mul, u, v] using congrArg σ.dual hb
  let p : Module.End ℂ V := 1 - s - t + s * t + t * s - s * t * s
  have hp : p.dualMap = 1 - σ.dual u - σ.dual v + σ.dual u * σ.dual v +
      σ.dual v * σ.dual u - σ.dual u * σ.dual v * σ.dual u := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro x
    rw [hu, hv]
    simp only [p, LinearMap.dualMap_apply, LinearMap.sub_apply, LinearMap.add_apply,
      Module.End.mul_apply, Module.End.one_apply, map_add, map_sub]
    abel
  have hinj : Function.Injective (fun f : Module.End ℂ V ↦ f.dualMap) := by
    intro f g h
    apply LinearMap.ext
    intro x
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro l
    exact DFunLike.congr_fun (DFunLike.congr_fun h l) x
  have hzero : p.dualMap = 0 ↔ p = 0 := by
    have hz : (0 : Module.End ℂ V).dualMap = 0 := by ext l x; simp
    rw [← hz, hinj.eq_iff]
  rw [containsRootPairSign_iff_exists_eigenvector,
    containsRootPairSign_iff_exists_eigenvector]
  change (∃ l : Module.Dual ℂ V, l ≠ 0 ∧ σ.dual u l = -l ∧ σ.dual v l = -l) ↔
    ∃ x : V, x ≠ 0 ∧ s x = -x ∧ t x = -x
  have h₁ := rankTwo_alternating_sum_eq_zero_iff (σ.dual u) (σ.dual v) hs' ht' hst'
  have h₂ := rankTwo_alternating_sum_eq_zero_iff s t hs ht hst
  have heq := h₁.symm.trans ((hp ▸ hzero).trans h₂)
  have hneg := not_congr heq
  push Not at hneg
  exact ⟨fun ⟨l, hl, h₁, h₂⟩ ↦ by
      obtain ⟨x, hx₁, hx₂, hx⟩ := hneg.mp ⟨l, h₁, h₂, hl⟩
      exact ⟨x, hx, hx₁, hx₂⟩,
    fun ⟨x, hx, h₁, h₂⟩ ↦ by
      obtain ⟨l, hl₁, hl₂, hl⟩ := hneg.mpr ⟨x, h₁, h₂, hx⟩
      exact ⟨l, hl, hl₁, hl₂⟩⟩

/-- In a reduced crystallographic root system with one root length,
petiteness is preserved by taking the dual.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem isPetiteWeylRepresentation_dual_iff_of_equal_rootLengths
    [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (B : P.InvariantForm)
    (hlen : ∀ i j, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j))
    (b : P.Base) (σ : Representation ℂ P.weylGroup V) :
    IsPetiteWeylRepresentation P b σ.dual ↔ IsPetiteWeylRepresentation P b σ := by
  have hempty := isEmpty_embeddedG2_of_equal_rootLengths P B hlen
  have heq (i j : ι) (h : AreAdjacentRoots P i j) :
      ContainsRootPairSign P σ.dual i j ↔ ContainsRootPairSign P σ i j :=
    containsRootPairSign_dual_iff_of_braid P σ i j
      (weylGroup_braid_of_odd_pairingIn P B hlen i j
        ((not_even_pairingIn_iff_areAdjacentRoots P B hlen i j).mpr h))
  refine ⟨fun h ↦ ⟨?_, fun S ↦ isEmptyElim S⟩, fun h ↦ ⟨?_, fun S ↦ isEmptyElim S⟩⟩
  · exact fun i hi j hj ha ↦ (not_congr (heq i j ha)).mp (h.1 i hi j hj ha)
  · exact fun i hi j hj ha ↦ (not_congr (heq i j ha)).mpr (h.1 i hi j hj ha)

end

section

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule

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
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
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
  [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] [Nontrivial F]
  [Module ℝ F] [IsScalarTower ℝ ℂ F]

attribute [local instance] petiteRotationTensorRealModule petiteRotationTensorScalarTower
attribute [local instance] LieRing.ofAssociativeRing

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- If a normalizer tensor representation admits a genuine petite
extension, its Weyl factor is petite.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem isPetiteWeylRepresentation_of_petite_normalizerTensor_extension
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    {N : Type*} [Group N] (D : Subgroup N) [D.Normal]
    (j : N →* Kₜ) (q : a.root → N) (hq : ∀ α, j (q α) = γ α (Real.pi / 2))
    (w : N ⧸ D ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (σ : Representation ℂ (Q).weylGroup V) (μ₀ : Representation ℂ Kₜ F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ F) μ₀)
    (hg₀ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₀)
    (hlev₀ : HasRepresentationLevelAtMost _ μ₀ hμ₀ (compactRootVectors hR) (1 / 2))
    (μ : Representation ℂ Kₜ (V ⊗[ℂ] F))
    (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ)
    (hgμ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ)
    (hlev : HasRepresentationLevelAtMost _ μ hμ (compactRootVectors hR) 2)
    (hres : μ.comp j = normalizerTensorRepresentation D (μ₀.comp j) (σ.comp w.toMonoidHom)) :
    IsPetiteWeylRepresentation Q b σ := by
  let A (α : a.root) := μ₀ (γ α Real.pi)
  let Z := compactRootVectors hR
  let L := finiteRepresentationDifferential inferInstance μ hμ
  have hadd (α : a.root) := (hR.2.2.2.2.2 α).2.1.2.2.1
  have hA (α : a.root) : A α * A α = -1 := by
    change μ₀ (γ α Real.pi) * μ₀ (γ α Real.pi) = -1
    rw [← map_mul, ← hadd, ← two_mul, hZ]
    exact LinearMap.ext hg₀
  have hL (α : a.root) : L (Z α) =
      (A α).lTensor V * ((σ (weylGroup.ofIdx Q α)).rTensor F - (1 / 2 : ℂ) • 1) := by
    have hs : (QuotientGroup.mk (q α) : N ⧸ D) ^ 2 = 1 := by
      apply w.injective
      rw [map_pow, hw, pow_two, weylGroup.ofIdx_mul_self, map_one]
    have hg : μ (γ α (2 * Real.pi)) = -1 := by
      rw [hZ]
      exact LinearMap.ext hgμ
    have hγ := (hR.2.2.2.2.2 α).2.1
    have hh := petite_normalizerTensor_rotation_differential D j (σ.comp w.toMonoidHom)
      _ μ₀ hμ₀ _ μ hμ hres (γ α) hγ.1 hγ.2.1 (hadd α) (hperiod α)
      (hlev₀.2 α) (hlev.2 α) hg (hA α) (q α) (hq α) hs
    simpa only [L, Z, compactRootVectors, A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      hw] using hh
  have hlen' (α β : a.root) : form.form ((Q).root α) ((Q).root α) =
      form.form ((Q).root β) ((Q).root β) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen α β]
  have hempty := isEmpty_embeddedG2_of_equal_rootLengths Q form.toInvariantForm hlen'
  refine ⟨?_, fun S ↦ isEmptyElim S⟩
  intro α _ β _ hAdj
  have hOdd := (not_even_pairingIn_iff_areAdjacentRoots Q form.toInvariantForm hlen' α β).mpr hAdj
  have hAB := genuine_halfRotations_anticommute_of_odd_pairingIn
    hR hp hi ha ρ hρ hρi μ₀ hg₀ α β (hZ β) hOdd
  have hDouble : ⁅Z α, ⁅Z α, Z β⁆⁆ = -Z β :=
    ((compactRootBracket_and_doubleBracket_of_equal_rootLengths hR hp hi ha ρ hρ hρi
      form hlen α β).2 hOdd).2
  have hMap (X Y : 𝔨) : L ⁅X, Y⁆ = ⁅L X, L Y⁆ :=
    finiteRepresentationDifferential_map_lie inferInstance μ hμ X Y
  have hDoubleL : ⁅L (Z α), ⁅L (Z α), L (Z β)⁆⁆ = -(L (Z β)) := by
    rw [← hMap, ← hMap, hDouble, map_neg]
  apply (petite_compact_rankTwo_relation_iff_of_odd_pairingIn Q form.toInvariantForm hlen'
    σ α β hOdd (A α) (A β) (hA α) (hA β) hAB).mp
  rw [← hL α, ← hL β, hDoubleL, neg_add_cancel]

end

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule

section Transport

variable {L H K N V W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] {I : ModelWithCorners ℝ L H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [Group N] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- A smooth compact representation may be realized on the specified
normalizer representation space by conjugating by the given equivalence. -/
theorem exists_smooth_compact_extension_of_normalizerEquiv
    (iN : N →* K) (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (μ : Representation ℂ K V) (hs : IsSmoothFiniteRepresentation (I := I) hV μ)
    (τ : Representation ℂ N W) (e : Representation.Equiv τ (μ.comp iN)) :
    ∃ (ν : Representation ℂ K W) (hsν : IsSmoothFiniteRepresentation (I := I) hW ν)
      (e' : Representation.Equiv ν μ), ν.comp iN = τ := by
  letI := hV; letI := hW
  let ν : Representation ℂ K W := e.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp μ
  let e' : Representation.Equiv ν μ := Representation.Equiv.mk e.toLinearEquiv (by
      intro g; apply LinearMap.ext; intro v; change e (e.symm (μ g (e v))) = μ g (e v)
      rw [e.apply_symm_apply])
  let hsν := isSmoothFiniteRepresentation_of_representationEquiv (V := W) hs e'.symm
  exact ⟨ν, hsν, e', MonoidHom.ext fun g ↦ e.symm.conj_apply_self g⟩

end Transport

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B : Subgroup G}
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

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

open RootPairing

local notation "Kₜ" => K̃[C, θ]
local notation "Q" => IsKilling.rootSystem a
local notation "𝔨" => GroupLieAlgebra IK Kₜ

open scoped MonoidAlgebra
set_option quotPrecheck false

local notation "Ac" => C.preimage (borelThetaIntersection θ B)
local notation "Mc" => C.preimage (compactCartanIntersection θ B)
local notation "N" => Kₜ ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N
local notation "iM" => coveredCartanInclusion hR
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kₜ)

attribute [local instance] fdRepModuleReal fdRepScalarTower
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- Every genuine petite compact type restricts irreducibly to the compact
normalizer and isotypically to the compact Cartan. Its Weyl multiplicity
representation is the dual of the Weyl factor in the tensor restriction.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem exists_petite_normalizerTensor_equiv_of_petite
    [Finite Mc] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (q : a.root → ↥N) (hq : ∀ α, iN (q α) = γ α (Real.pi / 2))
    (w : ↥N ⧸ D ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (hHalf : ∀ (δ : FDRep ℂ Mc), IsPseudosphericalMType hR δ.ρ →
      ∃ (μ₀ : Representation ℂ Kₜ δ) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM = δ.ρ ∧ HasRepresentationLevelAtMost _ μ₀ hs (compactRootVectors hR) (1 / 2))
    (μ : FDRep ℂ Kₜ)
    (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ)
    (hg : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ)
    (hμ : Representation.IsIrreducible μ.ρ)
    (hlev : HasRepresentationLevelAtMost _ μ.ρ hs (compactRootVectors hR) 2) :
    Representation.IsIrreducible (μ.ρ.comp iN) ∧
    ∃ (δ : FDRep ℂ Mc) (σ : FDRep ℂ (Q).weylGroup),
      IsPseudosphericalMType hR δ.ρ ∧ (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ ∧
      Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ ∧
      IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.ρ.comp iM))
        (Representation.asModule δ.ρ) ∧
      ∃ (μ₀ : Representation ℂ Kₜ δ) (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
        (hδ : μ₀.comp iM = δ.ρ),
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        Nonempty ((normalizerTensorRepresentation D (μ₀.comp iN) (σ.ρ.comp w.toMonoidHom)).Equiv
          (μ.ρ.comp iN)) ∧
        Nonempty ((compactMultiplicityRepresentation (A := Ac) (K := Kₜ) (μ := μ.ρ) hδ).Equiv
          ((Representation.dual σ.ρ).comp w.toMonoidHom)) := by
  classical
  let := hμ
  let τ := μ.ρ.comp iN
  let m := μ.ρ.comp iM
  have hgZ (α : a.root) : μ.ρ (γ α (2 * Real.pi)) = -1 := by
    rw [hZ]
    exact LinearMap.ext hg
  have hgen : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ γ p.1 p.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hi ha]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have hγ (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have ht : Representation.IsIrreducible τ :=
    isIrreducible_comp_of_genuine_petite_quarter_rotations inferInstance μ.ρ hs γ
      (fun i ↦ (hγ i).1) (fun i ↦ (hγ i).2.1) (fun i ↦ (hγ i).2.2.1)
      hperiod hgZ hlev.2 hgen iN (fun i ↦ ⟨q i, hq i⟩)
  let := ht
  let : Nontrivial (Representation.asModule μ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Kₜ] (Representation.asModule μ.ρ)
  let : Nontrivial μ := (Representation.asModuleEquiv μ.ρ).symm.toEquiv.nontrivial
  obtain ⟨δ, u, hδirr, hu⟩ := exists_irreducible_fdRep_intertwiner_of_finite m
  let := hδirr
  have hgδ : (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ := by
    intro v
    apply hu
    change u (δ.ρ (preimageCover C (compactCartanIntersection θ B)).z v) = u (-v)
    rw [u.isIntertwining, map_neg]
    exact hg (u v)
  have hmsq (α : a.root) :
      prescribedRootElements hR α ^ 2 = (preimageCover C (compactCartanIntersection θ B)).z := by
    apply Subtype.ext
    rw [pow_two]
    change (γ α Real.pi : E) * (γ α Real.pi : E) = C.z
    have h := congrArg Subtype.val ((hγ α).2.2.1 Real.pi Real.pi)
    rw [← two_mul, hZ] at h
    exact (show (C.z : E) = (γ α Real.pi : E) * (γ α Real.pi : E) from h).symm
  have hδp : IsPseudosphericalMType hR δ.ρ :=
    ⟨hδirr, fun α ↦ genuine_not_hasEigenvalue_neg_one _ _ hgδ _ (hmsq α)⟩
  obtain ⟨μ₀, hs₀, hδ, hlev₀⟩ := hHalf δ hδp
  have hg₀ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₀ := by
    intro v
    exact (DFunLike.congr_fun (DFunLike.congr_fun hδ _) v).trans (hgδ v)
  let τ₀ := μ₀.comp iN
  let d : D ≃* Mc := (normalizerCartanIntersectionEquiv Ac Kₜ).trans
    (MulEquiv.subgroupCongr (inf_comm Kₜ Ac))
  let : Finite D := Finite.of_equiv Mc d.symm.toEquiv
  have hδ' : τ₀.comp (D).subtype = δ.ρ.comp d.toMonoidHom := by
    rw [← hδ]
    rfl
  let : Representation.IsIrreducible (τ₀.comp (D).subtype) := by
    rw [hδ']
    exact (irreducible_comp_surjective_iff _ d.surjective δ.ρ).mpr hδirr
  let u' : Representation.IntertwiningMap (τ₀.comp (D).subtype) (τ.comp (D).subtype) :=
    ⟨u.toLinearMap, fun x ↦ by
      rw [hδ']
      exact u.isIntertwining' (d x)⟩
  let σQ := normalizerMultiplicityRepresentation D τ₀ τ
  let σ := σQ.comp w.symm.toMonoidHom
  have hσQ : Representation.IsIrreducible σQ :=
    normalizerMultiplicity_irreducible_of_contains D τ₀ τ u' hu
  have hσ : Representation.IsIrreducible σ :=
    (irreducible_comp_surjective_iff _ w.symm.surjective σQ).mpr hσQ
  have hσw : σ.comp w.toMonoidHom = σQ := by
    apply DFunLike.ext
    intro x
    change σQ (w.symm (w x)) = σQ x
    rw [w.symm_apply_apply]
  let ev₀ := normalizerMultiplicityEvaluationEquiv_of_finite D τ₀ τ u' hu
  let ev : (normalizerTensorRepresentation D τ₀ (σ.comp w.toMonoidHom)).Equiv τ :=
    Representation.Equiv.mk ev₀.toLinearEquiv (by
      intro g
      rw [hσw]
      exact ev₀.toIntertwiningMap.isIntertwining' g)
  let V := NormalizerMultiplicity D τ₀ τ
  let T := V ⊗[ℂ] (δ : Type)
  let : Module ℝ T := Module.restrictScalars ℝ ℂ T
  let : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
  obtain ⟨ν, hsν, eν, hν⟩ := exists_smooth_compact_extension_of_normalizerEquiv
    iN inferInstance inferInstance μ.ρ hs (normalizerTensorRepresentation D τ₀ (σ.comp w.toMonoidHom)) ev
  let e := eν.symm
  have hgν : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine (V := T) ν := by
    intro v; apply eν.injective
    exact (eν.toIntertwiningMap.isIntertwining _ _ _ v).trans
      ((hg (eν v)).trans (eν.toLinearEquiv.map_neg v).symm)
  have hlevν := (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hs hsν e (compactRootVectors hR) 2).mp hlev
  let : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Mc] (Representation.asModule δ.ρ)
  let : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  have hpσ : IsPetiteWeylRepresentation Q b σ :=
    isPetiteWeylRepresentation_of_petite_normalizerTensor_extension hR hp hi ha ρ hρ hρi
      form hlen b hZ hperiod D iN q hq w hw σ μ₀ hs₀ hg₀ hlev₀ ν hsν hgν hlevν hν
  refine ⟨ht, δ, FDRep.of σ, hδp, hgδ, hσ, hpσ, ?_, μ₀, hs₀, hδ, hlev₀, ⟨ev⟩, ?_⟩
  · exact isotypic_of_normalizerTensor_equiv_comp_denominator D d iN iM
      (fun _ ↦ rfl) δ.ρ μ₀ hδ (σ.comp w.toMonoidHom) μ.ρ ev
  · let : Finite ↥(Ac ⊓ Kₜ) := inferInstanceAs (Finite Mc)
    simpa only [dual_comp_mulEquiv, FDRep.of_ρ'] using
      nonempty_compactMultiplicity_equiv_dual_of_tensor hδ (σ.comp w.toMonoidHom) ev

end Langlands.RealCoveringGroups
