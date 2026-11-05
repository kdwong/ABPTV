import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance

/-!
# Infinitesimal extension for the prescribed normalized rotations

The square and signed conjugation laws here concern the actual endpoints
of the normalized rotations in the inverse-image Cartan subgroup.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B K M : Subgroup G}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : LieGroup IK (minSmoothness ℝ 3) (C.preimage K) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → C.preimage K}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local instance : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

omit [CompleteSpace EK] [IsTopologicalGroup E] in
/-- The square of an original Cartan endpoint belongs to the kernel of the
double cover, by the period of the projected matrix rotation.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem prescribedRootElements_sq_eq_one_or_kernel
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ γ)
    (α : a.root) (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 X = φ α (sl2TangentLieEquiv X)) :
    prescribedRootElements hR α ^ 2 = 1 ∨
      prescribedRootElements hR α ^ 2 = (preimageCover C M).z := by
  apply ((preimageCover C M).kernel_iff (prescribedRootElements hR α ^ 2)).mp
  apply Subtype.ext
  change C.proj ((γ α Real.pi : E) ^ 2) = 1
  rw [map_pow]
  change (C.proj.comp (C.preimage K).subtype (γ α Real.pi)) ^ 2 = 1
  have h := (hR.2.2.2.2.2 α).2.1.project_pi_eq_map_neg_one
    (hR.2.2.2.2.2 α).1.1 f hf hdf
  rw [h, ← map_pow, neg_one_sq, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- For the specified simple-root rotations, the genuine pseudospherical
finite Cartan action extends infinitesimally once the compact presentation
and the projected root weights are given.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem exists_lieHom_of_prescribedRootElements
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ γ)
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))
    {ι : Type*} (b : ι → a.root) (c : ι → ι → Fin 4)
    (e : (FreeLieAlgebra ℝ ι ⧸ compactRankTwoIdeal c) ≃ₗ⁅ℝ⁆ GroupLieAlgebra IK (C.preimage K))
    (he : ∀ i, e (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℝ i)) = compactRootVectors hR (b i))
    (f : ι → (RealCoveringGroup.RealSL 2 →* G))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f i) 1 X = φ (b i) (sl2TangentLieEquiv X))
    (hweight : ∀ i j, i ≠ j →
      LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR (b i) : E))
        (φ (b j) sl2E) = ((-1 : ℝ) ^ (c i j).val) • φ (b j) sl2E)
    (ρ : Representation ℂ (C.preimage M) V)
    (hg : (preimageCover C M).IsGenuine ρ) (hps : IsPseudosphericalMType hR ρ) :
    ∃ D : GroupLieAlgebra IK (C.preimage K) →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ i,
      D (compactRootVectors hR (b i)) = pseudosphericalEndpointOperator ρ
        (prescribedRootElements hR (b i)) := by
  let m (i : ι) := prescribedRootElements hR (b i)
  have hz : ρ (preimageCover C M).z = -1 := by
    ext v
    exact hg v
  refine exists_lieHom_of_endpoint_relations c _ e he ρ (preimageCover C M).z m hz
    (fun i ↦ prescribedRootElements_sq_eq_one_or_kernel hR (b i) (f i) (hf i) (hdf i))
    (fun i ↦ hps.2 (b i)) ?_
  · intro i j hij
    let s := (-1 : ℝ) ^ (c i j).val
    have hs : s = 1 ∨ s = -1 := by
      rcases Nat.even_or_odd (c i j).val with h | h
      · exact Or.inl h.neg_one_pow
      · exact Or.inr h.neg_one_pow
    have h := normalizedRootRotation_conj_of_upper_root_sign hR hp hi (m i) (b j) s hs
      (hweight i j hij) Real.pi
    by_cases hk : Even (c i j).val
    · rw [if_pos hk]
      have hs₁ : s = 1 := hk.neg_one_pow
      apply Subtype.ext
      exact h.trans (if_pos hs₁)
    · rw [if_neg hk]
      have hs₁ : s = -1 := (Nat.not_even_iff_odd.mp hk).neg_one_pow
      have hsne : s ≠ 1 := by rw [hs₁]; norm_num
      apply Subtype.ext
      rw [if_neg hsne] at h
      exact h.trans (congrArg (fun x : C.preimage K ↦ (x : E))
        (((hR.2.2.2.2.2 (b j)).2.1).map_neg Real.pi))

end Langlands.RealCoveringGroups
