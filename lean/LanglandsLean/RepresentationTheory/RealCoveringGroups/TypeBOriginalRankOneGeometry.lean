import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneCompactCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOne
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalFullPairedCompactProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProductPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import Mathlib.RepresentationTheory.Irreducible

/-! Rank-one compact weights and original contravariant multiplicities.

Full unverified draft. The final original algebraic application constructs
the nonlinear full turn and the actual quarter-turn Weyl comparison and
retains all four compact characters and both original inducing signs.
-/

noncomputable section

open Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Topology Classical Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option autoImplicit false

attribute [local instance] rankOneFDRepRealModule rankOneFDRepScalarTower

section OriginalRankOneGeometry

open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix RealCoveringGroup

attribute [local instance] LieRing.ofAssociativeRing

/-- The fixed line of negative transpose in the actual real special-linear
Lie algebra is the line of its compact generator. -/
theorem typeBRankOne_sl2_fixed_line (X : SpecialLinear.sl (Fin 2) ℝ)
    (hX : sl2NegativeTranspose X = X) :
    ∃ r : ℝ, X = r • sl2CompactGenerator := by
  have h00 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 0 0) hX
  have h11 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 1 1) hX
  have h01 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 0 1) hX
  change -X.val 0 0 = X.val 0 0 at h00
  change -X.val 1 1 = X.val 1 1 at h11
  change -X.val 1 0 = X.val 0 1 at h01
  refine ⟨X.val 0 1, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single,
      Matrix.single] <;> linarith

/-- The centralizer of the diagonal generator in the actual special-linear
Lie algebra is its diagonal line. -/
theorem typeBRankOne_sl2_diagonal_line (X : SpecialLinear.sl (Fin 2) ℝ)
    (hX : ⁅sl2H, X⁆ = 0) : ∃ r : ℝ, X = r • sl2H := by
  have h01 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 0 1) hX
  have h10 := congrArg (fun Y : SpecialLinear.sl (Fin 2) ℝ ↦ Y.val 1 0) hX
  have htr := X.property
  change Matrix.trace X.val = 0 at htr
  simp only [Matrix.trace, Fin.sum_univ_two] at htr
  norm_num [SpecialLinear.sl_bracket, sl2H, SpecialLinear.val_singleSubSingle,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
    LieRing.of_associative_ring_bracket] at h01 h10
  refine ⟨X.val 0 0, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, SpecialLinear.val_singleSubSingle, Matrix.single] <;> linarith

set_option maxHeartbeats 1000000 in
/-- An automorphism of the real special-linear Lie algebra which preserves
the compact line acts on that line by one of its two signs. -/
theorem typeBRankOne_sl2_compact_line_sign
    (T : SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℝ)
    (r : ℝ) (hT : T sl2CompactGenerator = r • sl2CompactGenerator) :
    r = 1 ∨ r = -1 := by
  have htriple (X : SpecialLinear.sl (Fin 2) ℝ) :
      ⁅sl2CompactGenerator, ⁅sl2CompactGenerator, ⁅sl2CompactGenerator, X⁆⁆⁆ =
        (-4 : ℝ) • ⁅sl2CompactGenerator, X⁆ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single,
        SpecialLinear.sl_bracket, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
        LieRing.of_associative_ring_bracket] <;> ring
  have hz : sl2CompactGenerator ≠ 0 := by
    intro H
    have H01 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 1) H
    norm_num [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single, Matrix.single] at H01
  have hr : r ≠ 0 := by
    intro H
    rw [H, zero_smul] at hT
    exact hz (T.injective (hT.trans (map_zero T).symm))
  have H := congrArg T (htriple (T.symm sl2H))
  simp only [T.map_lie, map_smul, hT, T.apply_symm_apply, smul_lie, lie_smul,
    smul_smul] at H
  have H01 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 1) H
  norm_num [sl2CompactGenerator, sl2H, sl2E, sl2F, SpecialLinear.val_single,
    SpecialLinear.val_singleSubSingle, SpecialLinear.sl_bracket, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.single, LieRing.of_associative_ring_bracket] at H01
  have hpoly : r * (r^2 - 1) = 0 := by nlinarith
  have hsq : r^2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hr)
  exact sq_eq_one_iff.mp hsq

variable {EG HG EK HK EA HA G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}

local notation "𝔤" => GroupLieAlgebra IG G
local notation "ISL" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance rankOneOriginalGeometryFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance rankOneOriginalGeometryRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- In original rank one the given nonzero normalized root homomorphism
is an isomorphism of Lie algebras. -/
def typeBRankOne_originalRootLieEquiv
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (hφ : φ ≠ 0) :
    SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ 𝔤 := by
  have hinj := sl2Hom_injective_of_ne_zero φ hφ
  have hupper : Module.finrank ℝ 𝔤 ≤ 3 := by
    rw [← eB.toLinearEquiv.finrank_eq]
    exact typeB_finrank_le_three_rank_one
  have hd : Module.finrank ℝ (SpecialLinear.sl (Fin 2) ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℝ), Fintype.card_fin]
  have hlower := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hinj
  rw [hd] at hlower
  let L := LinearEquiv.ofInjectiveOfFinrankEq φ.toLinearMap hinj
    (hd.trans (le_antisymm hupper hlower).symm)
  exact { L with map_lie' := fun {x y} ↦ φ.map_lie x y }

variable (C : AlgebraicDoubleCover G E)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "p" => C.proj.comp (K̃).subtype

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
  [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))] [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]
  [IsKilling ℝ (GroupLieAlgebra IG G)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

include hR

set_option backward.isDefEq.respectTransparency false in
/-- The actual tangent map of each original rank-one normalized compact
rotation is bijective. The original covering projection and fixed-subgroup
differential identify its image, without any supplied circle comparison. -/
theorem typeBRankOne_original_rotation_tangent_bijective
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0) := by
  let D := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  let d := (mfderiv IK IG p (1 : K̃)).toLinearMap
  let Z := compactRootVectors hR α
  have hrot := (hR.2.2.2.2.2 α).2.1
  letI : Finite (p).ker := preimage_proj_comp_ker_finite C K₀
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker p hproj
  have hD : ∀ X, D X = φ α X := fun _ ↦ rfl
  have hZ : d Z = D sl2CompactGenerator := hrot.mfderiv_rootCompactGenerator hproj
  have hfix (Y : GroupLieAlgebra IK K̃) :
      mulAutDifferential θ hs hi (d Y) = d Y := by
    have H := range_mfderiv_preimage_cartanFixedSubgroup θ C hs hi hp hproj
    have hY : d Y ∈ (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule := by
      rw [← H]
      exact ⟨Y, rfl⟩
    exact (mem_fixedLieSubalgebra _ _).mp hY
  have hspan (Y : GroupLieAlgebra IK K̃) : ∃ r : ℝ, Y = r • Z := by
    let X := D.symm (d Y)
    have hX : sl2NegativeTranspose X = X := by
      apply D.injective
      change φ α (sl2NegativeTranspose X) = D X
      rw [(hR.2.2.2.2.2 α).1.2.2.2.2.2]
      rw [← hD X]
      simpa only [X, D.apply_symm_apply] using hfix Y
    obtain ⟨r, hr⟩ := typeBRankOne_sl2_fixed_line X hX
    refine ⟨r, hdi ?_⟩
    calc
      d Y = D X := (D.apply_symm_apply (d Y)).symm
      _ = D (r • sl2CompactGenerator) := congrArg D hr
      _ = d (r • Z) := by rw [map_smul, map_smul, hZ]
  have hZne : Z ≠ 0 := by
    intro H
    have H' : sl2CompactGenerator = 0 := D.injective (by
      change D sl2CompactGenerator = D 0
      rw [← hZ, H, map_zero, map_zero])
    have H01 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 1) H'
    norm_num [sl2CompactGenerator, sl2E, sl2F, SpecialLinear.val_single, Matrix.single] at H01
  have hdf (r : ℝ) : mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0 r = r • Z := by
    have H := (mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0).map_smul r (1 : ℝ)
    simpa [Z, compactRootVectors, rootCompactGenerator_eq_mfderiv] using H
  constructor
  · intro r s H
    rw [hdf, hdf] at H
    exact smul_left_injective ℝ hZne H
  · intro Y
    obtain ⟨r, hr⟩ := hspan Y
    exact ⟨r, (hdf r).trans hr.symm⟩

/-- Each original rank-one normalized root rotation parametrizes the entire
original compact covering subgroup. -/
theorem typeBRankOne_original_rotation_surjective
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root) :
    Function.Surjective (rot α) := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  exact typeBRankOne_rotation_surjective (rot α) hrot.1 hrot.2.1 hrot.2.2.1
    (typeBRankOne_original_rotation_tangent_bijective C θ hs hi B a φ rot hR
      eB hp hproj α).surjective

/-- Every original normalized compact root vector in rank one is one of
the two signs of any fixed original normalized root vector. -/
theorem typeBRankOne_original_rootVector_sign
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hproj : ContMDiff IK IG ∞ p) (α β : a.root) :
    compactRootVectors hR β = compactRootVectors hR α ∨
      compactRootVectors hR β = -compactRootVectors hR α := by
  let Dα := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  let Dβ := typeBRankOne_originalRootLieEquiv eB (φ β) (hR.2.2.2.2.2 β).1.2.1
  let T := Dβ.trans Dα.symm
  have hA (X) : Dα X = φ α X := rfl
  have hB (X) : Dβ X = φ β X := rfl
  have hT (X) : Dα (T X) = Dβ X := by
    change Dα (Dα.symm (Dβ X)) = Dβ X
    exact Dα.apply_symm_apply (Dβ X)
  have hfixed : sl2NegativeTranspose (T sl2CompactGenerator) = T sl2CompactGenerator := by
    apply Dα.injective
    change φ α (sl2NegativeTranspose (T sl2CompactGenerator)) = Dα (T sl2CompactGenerator)
    rw [(hR.2.2.2.2.2 α).1.2.2.2.2.2]
    rw [← hA (T sl2CompactGenerator), hT]
    simpa only [hB, normalizedRootGenerator] using
      normalizedRootGenerator_cartan_fixed (hR.2.2.2.2.2 β).1
  obtain ⟨r, hr⟩ := typeBRankOne_sl2_fixed_line (T sl2CompactGenerator) hfixed
  have hφsign : φ β sl2CompactGenerator = φ α sl2CompactGenerator ∨
      φ β sl2CompactGenerator = -(φ α sl2CompactGenerator) := by
    rcases typeBRankOne_sl2_compact_line_sign T r hr with h | h
    · left
      have H := congrArg Dα hr
      rw [hT, map_smul] at H
      simpa only [h, hA, hB, one_smul, neg_one_smul] using H
    · right
      have H := congrArg Dα hr
      rw [hT, map_smul] at H
      simpa only [h, hA, hB, one_smul, neg_one_smul] using H
  letI : Finite (p).ker := preimage_proj_comp_ker_finite C K₀
  have hdi := injective_mfderiv_of_finite_ker p hproj
  have hα := ((hR.2.2.2.2.2 α).2.1).mfderiv_rootCompactGenerator hproj
  have hβ := ((hR.2.2.2.2.2 β).2.1).mfderiv_rootCompactGenerator hproj
  rcases hφsign with h | h
  · exact Or.inl (hdi (hβ.trans (h.trans hα.symm)))
  · exact Or.inr (hdi (by rw [map_neg]; exact hβ.trans (h.trans (congrArg Neg.neg hα.symm))))

/-- The original rank-one root rotations agree or differ by reversing the
entire real parameter. -/
theorem typeBRankOne_original_rootRotation_sign
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hproj : ContMDiff IK IG ∞ p) (α β : a.root) :
    (∀ t, rot β t = rot α t) ∨ (∀ t, rot β t = rot α (-t)) := by
  let hα := (hR.2.2.2.2.2 α).2.1
  let hβ := (hR.2.2.2.2.2 β).2.1
  rcases typeBRankOne_original_rootVector_sign C θ hs hi B a φ rot hR eB hproj α β with H | H
  · left
    have Hd : mfderiv 𝓘(ℝ, ℝ) IK (rot β) 0 1 =
        mfderiv 𝓘(ℝ, ℝ) IK (rot α) 0 1 := H
    exact congrFun (smooth_oneParameter_eq_of_mfderiv_eq hβ.1 hα.1 hβ.2.1 hα.2.1
      hβ.2.2.1 hα.2.2.1 Hd)
  · right
    let η := fun t : ℝ ↦ rot α (-t)
    have hη : ContMDiff 𝓘(ℝ, ℝ) IK ∞ η := hα.1.comp contDiff_neg.contMDiff
    have hη₀ : η 0 = 1 := by simp [η, hα.2.1]
    have hηadd (s t : ℝ) : η (s + t) = η s * η t := by simp only [η, neg_add, hα.2.2.1]
    have Hd : rootCompactGenerator (I := IK) (rot β) hβ.2.1 =
        rootCompactGenerator (I := IK) η hη₀ := by
      rw [rootCompactGenerator_reverse (rot α) hα.1 hα.2.1]
      exact H
    exact congrFun (smooth_oneParameter_eq_of_mfderiv_eq hβ.1 hη hβ.2.1 hη₀
      hβ.2.2.1 hηadd Hd)

/-- Local smooth coordinates supplied by the original normalized rotation,
with no additional manifold structure on the covering group. -/
theorem typeBRankOne_original_rotation_localDiffeomorph
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) IK ∞ (rot α) := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  exact typeBRankOne_rotation_localDiffeomorph (rot α) hrot.1 hrot.2.1 hrot.2.2.1
    (typeBRankOne_original_rotation_tangent_bijective C θ hs hi B a φ rot hR
      eB hp hproj α)

variable (f : a.root → RealSL 2 →* G)
  (hf : ∀ α, ContMDiff ISL IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra ISL (RealSL 2)),
    mfderiv ISL IG (f α) 1 X = φ α (sl2TangentLieEquiv X))

/-- The original rank-one split Cartan has dimension one. -/
theorem typeBRankOne_original_cartan_finrank
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (α : a.root) : Module.finrank ℝ a = 1 := by
  let D := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  let H : a := ⟨φ α sl2H, (hR.2.2.2.2.2 α).1.2.2.1⟩
  have hH : H ≠ 0 := by
    intro Hz
    have H' : D sl2H = 0 := congrArg Subtype.val Hz
    exact sl2_isSl2Triple.1 (D.injective (H'.trans (map_zero D).symm))
  apply (finrank_eq_one_iff_of_nonzero' H hH).mpr
  intro X
  let Y := D.symm (X : 𝔤)
  have hD (Z) : D Z = φ α Z := rfl
  have hDY : D Y = (X : 𝔤) := D.apply_symm_apply (X : 𝔤)
  have hY : ⁅sl2H, Y⁆ = 0 := by
    apply D.injective
    change D ⁅sl2H, Y⁆ = D 0
    rw [D.map_lie, map_zero, hD sl2H, hDY]
    change ⁅(H : 𝔤), (X : 𝔤)⁆ = 0
    exact congrArg (fun Z : a ↦ (Z : 𝔤)) (LieModule.IsTrivial.trivial H X)
  obtain ⟨r, hr⟩ := typeBRankOne_sl2_diagonal_line Y hY
  refine ⟨r, Subtype.ext ?_⟩
  calc
    ((r • H : a) : 𝔤) = D (r • sl2H) := (map_smul D r sl2H).symm
    _ = D Y := congrArg D hr.symm
    _ = X := D.apply_symm_apply (X : 𝔤)

/-- All original roots have the same length in rank one. -/
theorem typeBRankOne_original_rootLength_eq
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (α β : a.root) :
    ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength β := by
  let Q := IsKilling.rootSystem a
  let form := Q.posRootForm ℤ
  have hdim : Module.finrank ℝ (Module.Dual ℝ a) = 1 := by
    rw [Subspace.dual_finrank_eq,
      typeBRankOne_original_cartan_finrank C θ hs hi B a φ rot hR eB α]
  have hdep : ¬ LinearIndependent ℝ ![Q.root α, Q.root β] := by
    intro H
    have Hcard := H.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at Hcard
    omega
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := Q) α β hdep with H | H
  · apply FaithfulSMul.algebraMap_injective ℤ ℝ
    rw [form.algebraMap_rootLength, form.algebraMap_rootLength, H]
  · apply FaithfulSMul.algebraMap_injective ℤ ℝ
    rw [form.algebraMap_rootLength, form.algebraMap_rootLength, H]
    simp

include hf hdf in
/-- The original integrated root map in rank one is a group isomorphism.
Its nontrivial scalar image follows from the original nonlinear full turn. -/
theorem exists_typeBRankOne_originalGroupEquiv [ConnectedSpace G]
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hproj : ContMDiff IK IG ∞ p)
    (α : a.root) (hperiod : (rot α (2 * Real.pi) : E) = C.z) :
    ∃ e : RealSL 2 ≃ₜ* G, e.toMonoidHom = f α := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  letI : ConnectedSpace (RealSL 2) :=
    sl2IwasawaHomeomorph.symm.surjective.connectedSpace sl2IwasawaHomeomorph.symm.continuous
  let D := typeBRankOne_originalRootLieEquiv eB (φ α) (hR.2.2.2.2.2 α).1.2.1
  have hbij : Function.Bijective
      (LieGroups.homLieDifferential (I := ISL) (J := IG) (f α)) := by
    have H : (LieGroups.homLieDifferential (I := ISL) (J := IG) (f α) :
        GroupLieAlgebra ISL (RealSL 2) → 𝔤) = D ∘ sl2TangentLieEquiv := funext (hdf α)
    rw [H]
    exact D.bijective.comp sl2TangentLieEquiv.bijective
  have hlocal := LieGroups.isLocalDiffeomorph_hom_of_bijective_differential (f α) (hf α) hbij
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hneg : f α (-1) ≠ 1 := by
    intro H
    have hπ := hrot.project_pi_eq_map_neg_one hproj (f α) (hf α) (hdf α)
    change C.proj (rot α Real.pi : E) = f α (-1) at hπ
    rw [H] at hπ
    have hsq : (rot α Real.pi : E)^2 = 1 := by
      rcases (C.kernel_iff _).mp hπ with h | h
      · rw [h, one_pow]
      · rw [h, pow_two, C.z_mul_z]
    have htwo : (rot α (2 * Real.pi) : E) = (rot α Real.pi : E)^2 := by
      simpa only [← two_mul, pow_two, Subgroup.coe_mul] using
        congrArg (fun k : K̃ ↦ (k : E)) (hrot.2.2.1 Real.pi Real.pi)
    exact C.z_ne_one (hperiod.symm.trans (htwo.trans hsq))
  exact exists_realSL2_mulHomeomorph_of_local_of_neg_one (f α) hlocal.isLocalHomeomorph hneg

omit hR in
private theorem rankOne_rotation_int_mul {K : Type*} [Group K]
    (γ : ℝ → K) (h₀ : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (n : ℤ) (t : ℝ) : γ ((n : ℝ) * t) = (γ t)^n := by
  let r : Multiplicative ℝ →* K :=
    { toFun := fun s ↦ γ s.toAdd
      map_one' := h₀
      map_mul' := fun s u ↦ hadd s.toAdd u.toAdd }
  have H := map_zpow r (Multiplicative.ofAdd t) n
  change γ ((Multiplicative.ofAdd t ^ n).toAdd) = (γ t)^n at H
  simpa only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] using H

include hf hdf in
/-- The kernel of the original rank-one rotation is exactly four pi times
the integers. Both directions concern the actual original covering group. -/
theorem typeBRankOne_original_rotation_kernel [ConnectedSpace G]
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p) (α : a.root)
    (hperiod : (rot α (2 * Real.pi) : E) = C.z) (t : ℝ) :
    rot α t = 1 ↔ ∃ n : ℤ, t = (n : ℝ) * (4 * Real.pi) := by
  obtain ⟨e, he⟩ := exists_typeBRankOne_originalGroupEquiv C θ hs hi B a φ rot hR
    f hf hdf eB hproj α hperiod
  have hfi : Function.Injective (f α) := by rw [← he]; exact e.injective
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hfour : rot α (4 * Real.pi) = 1 :=
    hrot.four_pi_of_integrates C hp K₀ hproj (f α) (hf α) (hdf α)
  constructor
  · intro ht
    have hb : sl2Rotation t = 1 := hfi (by
      rw [← congrFun (hrot.project_eq_map_sl2Rotation hproj (f α) (hf α) (hdf α)) t,
        ht, map_one, map_one])
    have hc : Real.cos t = 1 := by
      simpa [sl2Rotation] using congrArg
        (fun g : RealSL 2 ↦ g.val (0 : Fin 2) (0 : Fin 2)) hb
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).mp hc
    have hkE : C.z^k = 1 := by
      have H := congrArg (fun u : K̃ ↦ (u : E))
        (rankOne_rotation_int_mul (rot α) hrot.2.1 hrot.2.2.1 k (2 * Real.pi))
      rw [hk, ht] at H
      simpa [hperiod] using H.symm
    have hkeven : Even k := by
      rcases Int.even_or_odd k with h | h
      · exact h
      · obtain ⟨b, hb⟩ := h
        have hk' : k = 2 * b + 1 := by omega
        have hz2 : C.z^(2 : ℤ) = 1 := by simp [pow_two, C.z_mul_z]
        have H : C.z^k = C.z := by rw [hk', _root_.zpow_add, _root_.zpow_mul, hz2]; simp
        exact (C.z_ne_one (H.symm.trans hkE)).elim
    obtain ⟨b, hb⟩ := hkeven
    refine ⟨b, ?_⟩
    rw [← hk, hb]
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    rw [rankOne_rotation_int_mul (rot α) hrot.2.1 hrot.2.2.1, hfour, _root_.one_zpow]

/-- Elements of the original compact Cartan fix the original diagonal
root direction under the actual group adjoint action. -/
theorem typeBRankOne_original_cartan_fixes_diagonal
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G)) (α : a.root) (m : M̃) :
    LieGroups.lieAdjoint (I := IG) (C.proj (m : E)) (φ α sl2H) = φ α sl2H := by
  let hA := hR.2.2.2.1
  let hH : a := ⟨φ α sl2H, (hR.2.2.2.2.2 α).1.2.2.1⟩
  let X := (subgroupLieAlgebraEquiv A₀ hA).symm hH
  have hdX : mfderiv IA IG (A₀).subtype (1 : A₀) X = φ α sl2H := by
    rw [← subgroupLieAlgebraEquiv_apply]
    exact congrArg Subtype.val ((subgroupLieAlgebraEquiv A₀ hA).apply_symm_apply hH)
  let g := C.proj (m : E)
  let c := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff IG IG ∞ c := LieGroups.contMDiff_conjugation (I := IG) g
  have he : c.comp (A₀).subtype = (A₀).subtype := by
    ext x
    change g * (x : G) * g⁻¹ = (x : G)
    rw [(hAcomm ⟨g, m.property.1⟩ x).eq, mul_assoc, mul_inv_cancel, mul_one]
  have H := LieGroups.homLieDifferential_comp (A₀).subtype c hA.1 hc
  rw [he] at H
  have H' := (congrArg (fun L ↦ L X) H).symm
  change LieGroups.lieAdjoint (I := IG) g
      (mfderiv IA IG (A₀).subtype (1 : A₀) X) =
    mfderiv IA IG (A₀).subtype (1 : A₀) X at H'
  rw [hdX] at H'
  exact H' 

include hf hdf in
/-- The actual original rank-one compact Cartan is generated by the
prescribed original half turn. -/
theorem typeBRankOne_original_cartan_cyclic
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ p)
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G)) (α : a.root) :
    (∀ m : M̃, ∃ k : ℤ, (prescribedRootElements hR α)^k = m) ∧
      Subgroup.closure ({prescribedRootElements hR α} : Set M̃) = ⊤ := by
  have hrot := (hR.2.2.2.2.2 α).2.1
  have Hm (m : M̃) : ∃ k : ℤ, (prescribedRootElements hR α)^k = m := by
    obtain ⟨t, ht⟩ := typeBRankOne_original_rotation_surjective C θ hs hi B a φ rot hR
      eB hp hproj α (coveredCartanInclusion hR m)
    have hformula := (original_rootRotation_lieAdjoint_cartan_and_upper IG IK p hproj
      (φ α) (rot α) hrot (f α) (hf α) (hdf α) t).1
    rw [ht] at hformula
    have hfix := typeBRankOne_original_cartan_fixes_diagonal C θ hs hi B a φ rot hR hAcomm α m
    change LieGroups.lieAdjoint (I := IG) (C.proj (m : E)) (φ α sl2H) = _ at hformula
    rw [hfix] at hformula
    have hsl : sl2H = Real.cos (2 * t) • sl2H -
        (2 * Real.sin (2 * t)) • sl2E + Real.sin (2 * t) • sl2CompactGenerator := by
      apply sl2Hom_injective_of_ne_zero (φ α) (hR.2.2.2.2.2 α).1.2.1
      simpa only [map_add, map_sub, map_smul, normalizedRootGenerator] using hformula
    have H00 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℝ ↦ X.val 0 0) hsl
    have hc : Real.cos (2 * t) = 1 := by
      simpa [sl2H, sl2E, sl2F, sl2CompactGenerator, SpecialLinear.val_single,
        SpecialLinear.val_singleSubSingle, Matrix.single] using H00.symm
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (2 * t)).mp hc
    have ht' : (k : ℝ) * Real.pi = t := by linarith
    refine ⟨k, ?_⟩
    apply Subtype.ext
    have H := congrArg (fun x : K̃ ↦ (x : E))
      (rankOne_rotation_int_mul (rot α) hrot.2.1 hrot.2.2.1 k Real.pi)
    rw [ht', ht] at H
    have hcm : (coveredCartanInclusion hR m : E) = (m : E) := rfl
    have hpres : (prescribedRootElements hR α : E) = (rot α Real.pi : E) := rfl
    rw [Subgroup.coe_zpow, hpres]
    exact H.symm.trans hcm
  refine ⟨Hm, ?_⟩
  apply top_unique
  intro m _
  obtain ⟨k, rfl⟩ := Hm m
  exact (Subgroup.closure ({prescribedRootElements hR α} : Set M̃)).zpow_mem
    (Subgroup.subset_closure (Set.mem_singleton _)) k

local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

section MatrixQuarterComparison

local notation "J₁" => Fin 1
local notation "T₁" => Unit ⊕ J₁
local notation "Mat₁" => Matrix (T₁ ⊕ J₁) (T₁ ⊕ J₁) ℝ
local notation "emb₁" => (Function.Embedding.inr : J₁ ↪ T₁)
local notation "Nm₁" => orthogonalProductSplitNormalizer emb₁

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

local instance (priority := 2000) rankOneQuarterMatrixTopology : TopologicalSpace Mat₁ :=
  let N : NormedAddCommGroup Mat₁ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

set_option backward.isDefEq.respectTransparency false in
/-- The actual original rank-one normalizer and its quarter-turn comparison
are constructed from the original matrix coordinates. -/
theorem exists_typeBRankOne_originalQuarterComparison_of_matrix_coordinates
    [IsKilling ℝ (typeB (Fin 1) ℝ)]
    (hproj : ContMDiff IK IG ∞ p)
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Mat₁ˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat₁) ∞ F)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T₁ J₁ ℝ)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat₁))
    (x : a ≃ₗ[ℝ] (J₁ → ℝ))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat₁) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb₁ (x X))
        (orthogonalProductSplitDiagonal emb₁ (x X))ᵀ 0)
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J₁ ℝ)).root)
    (hu : ∀ (β : a.root) (X : a), β.1 X = (u β).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T₁ ℝ × Matrix.specialOrthogonalGroup J₁ ℝ))
    (hcs : Function.Surjective c)
    (hblock : ∀ k : K₀, (F k.val : Mat₁) = orthogonalProductBlockMatrix (c k))
    (hmem : ∀ g : G, g ∈ A₀ ↔ (F g : Mat₁) ∈ orthogonalSplitCartanMatrices emb₁)
    (hdir : ∀ t : J₁ → ℝ, ∃ g : A₀,
      (F g.val : Mat₁).toBlocks₁₂ = orthogonalProductSplitDiagonal emb₁ t) :
    ∃ (q : a.root → Ñ) (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup),
      (∀ β, (q β : E) = (rot β (Real.pi / 2) : E)) ∧
        ∀ β, w (QuotientGroup.mk (q β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β := by
  classical
  let L₀ := (K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G)
  let wm := orthogonalProductSplitWeylAction emb₁
  obtain ⟨_, q₀, _, _, _, hq₀⟩ := exists_orthogonalProductCompactWeylEquiv_of_range_preimage
    A₀ emb₁ F hmem hdir (K₀).subtype Subtype.val_injective c hcs hblock wm
    typeB_splitWeylAction_mem_ker_iff_cartan
  let q₁ := q₀.trans typeB_splitWeylEquiv
  have hq₁ (g : L₀) (v : Nm₁) (k : K₀)
      (hg : (K₀).subtype k = g.val) (hk : c k = v.val) :
      q₁ (QuotientGroup.mk g) = wm v := by
    change typeB_splitWeylEquiv (q₀ (QuotientGroup.mk g)) = wm v
    rw [hq₀ g v k hg hk]
    rfl
  let idG := MonoidHom.id G
  have hid (X : 𝔤) : LieGroups.homLieDifferential (I := IG) (J := IG) idG X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := IG) (G := G)) X
  let k (β : a.root) : K₀ := (preimageCover C K₀).proj (rot β (Real.pi / 2))
  obtain ⟨w₀, v₀, hv₀, hw₀⟩ := exists_typeB_prescribedQuarter_weylEquiv_of_projection
    p a θ hs hi ha φ (fun β ↦ (hR.2.2.2.2.2 β).1) rot
    (fun β ↦ (hR.2.2.2.2.2 β).2.1) d x hx u hu idG contMDiff_id Function.injective_id
    (fun X ↦ ⟨X, hid X⟩) F hF (fun X ↦ by rw [hid, hd]) A₀ hmem hdir
    (K₀).subtype c hblock k (fun _ ↦ rfl) q₁ hq₁
  have hrange : (K₀).subtype.range = K₀ := by
    ext g
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.property, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
  have Hdata : ∃ (r : a.root → ↥(K₀ ⊓ Subgroup.normalizer (A₀ : Set G)))
      (wB : (↥(K₀ ⊓ Subgroup.normalizer (A₀ : Set G)) ⧸
        (A₀).subgroupOf (K₀ ⊓ Subgroup.normalizer (A₀ : Set G))) ≃* (IsKilling.rootSystem a).weylGroup),
      (∀ β, (r β : G) = p (rot β (Real.pi / 2))) ∧
      ∀ β, wB (QuotientGroup.mk (r β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β := by
    have H : ∃ (r : a.root → L₀) (wB : (L₀ ⧸ (A₀).subgroupOf L₀) ≃*
        (IsKilling.rootSystem a).weylGroup),
        (∀ β, (r β : G) = p (rot β (Real.pi / 2))) ∧
        ∀ β, wB (QuotientGroup.mk (r β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β :=
      ⟨v₀, q₁.trans w₀, hv₀, hw₀⟩
    change (∃ (r : a.root → ↥((K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G)))
      (wB : (↥((K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G)) ⧸
        (A₀).subgroupOf ((K₀).subtype.range ⊓ Subgroup.normalizer (A₀ : Set G))) ≃*
          (IsKilling.rootSystem a).weylGroup),
        (∀ β, (r β : G) = p (rot β (Real.pi / 2))) ∧
        ∀ β, wB (QuotientGroup.mk (r β)) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) at H
    rw [hrange] at H
    exact H
  obtain ⟨r, wB, hr, hwB⟩ := Hdata
  let q (β : a.root) : Ñ :=
    ⟨(rot β (Real.pi / 2) : E), (rot β (Real.pi / 2)).property,
      ((A₀).le_normalizer_comap C.proj) (by
        change p (rot β (Real.pi / 2)) ∈ Subgroup.normalizer (A₀ : Set G)
        rw [← hr β]
        exact (r β).property.2)⟩
  let w := (normalizerQuotientComapEquiv C.proj C.surjective A₀ K₀).trans wB
  refine ⟨q, w, fun _ ↦ rfl, ?_⟩
  intro β
  have Hval : C.proj (q β : E) = (r β : G) := (hr β).symm
  let rβ : ↥(K₀ ⊓ Subgroup.normalizer (A₀ : Set G)) :=
    ⟨C.proj (q β : E), by rw [Hval]; exact (r β).property⟩
  change wB (QuotientGroup.mk rβ) = _
  have H : rβ = r β := Subtype.ext Hval
  exact (congrArg (fun n ↦ wB (QuotientGroup.mk n)) H).trans (hwB β)

end MatrixQuarterComparison

include hf hdf in
/-- The actual original quarter-turn class generates the full original
Weyl quotient and is its nonidentity involution. -/
theorem typeBRankOne_originalWeyl_quarter_data
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤) (hproj : ContMDiff IK IG ∞ p)
    (hAcomm : ∀ x y : A₀, Commute (x : G) (y : G)) (α : a.root)
    (q : a.root → Ñ) (hq : ∀ β, (q β : E) = (rot β (Real.pi / 2) : E))
    (w : (Ñ ⧸ D̃) ≃* (IsKilling.rootSystem a).weylGroup)
    (hw : ∀ β, w (QuotientGroup.mk (q β)) =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β) :
    (QuotientGroup.mk (q α) : Ñ ⧸ D̃)^2 = 1 ∧
      (QuotientGroup.mk (q α) : Ñ ⧸ D̃) ≠ 1 ∧
      Subgroup.closure ({QuotientGroup.mk (q α)} : Set (Ñ ⧸ D̃)) = ⊤ := by
  let π := QuotientGroup.mk' D̃
  have hrot := (hR.2.2.2.2.2 α).2.1
  have hq2 : π (q α)^2 = 1 := by
    have Hval : (q α : E)^2 = (rot α Real.pi : E) := by
      rw [pow_two, hq]
      have H := congrArg (fun k : K̃ ↦ (k : E))
        (hrot.2.2.1 (Real.pi / 2) (Real.pi / 2))
      rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at H
      simpa only [Subgroup.coe_mul] using H.symm
    have HD : (q α)^2 ∈ D̃ := by
      change C.proj ((q α : E)^2) ∈ A₀
      rw [Hval]
      exact (prescribedRootElements hR α).property.1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff ((q α)^2)).mpr HD
  have hqne : π (q α) ≠ 1 := by
    intro Hzero
    have HD := (QuotientGroup.eq_one_iff (q α)).mp Hzero
    let m : M̃ := ⟨(q α : E), HD, (q α).property.1⟩
    have Hfix := typeBRankOne_original_cartan_fixes_diagonal C θ hs hi B a φ rot hR hAcomm α m
    have Hformula := (original_rootRotation_lieAdjoint_cartan_and_upper IG IK p hproj
      (φ α) (rot α) hrot (f α) (hf α) (hdf α) (Real.pi / 2)).1
    have Hfix' : LieGroups.lieAdjoint (I := IG) (p (rot α (Real.pi / 2)))
        (φ α sl2H) = φ α sl2H := by
      change LieGroups.lieAdjoint (I := IG) (C.proj (q α : E)) (φ α sl2H) = _ at Hfix
      change LieGroups.lieAdjoint (I := IG) (C.proj (rot α (Real.pi / 2) : E)) (φ α sl2H) = _
      rwa [hq] at Hfix
    rw [Hfix', show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi] at Hformula
    simp only [neg_one_smul, zero_smul, mul_zero, sub_zero, add_zero] at Hformula
    have Htwo : (2 : ℝ) • φ α sl2H = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp Hformula
    have Hz : φ α sl2H = 0 := (smul_eq_zero.mp Htwo).resolve_left (by norm_num)
    have HH : sl2H = 0 := sl2Hom_injective_of_ne_zero (φ α)
      (hR.2.2.2.2.2 α).1.2.1 (Hz.trans (map_zero (φ α)).symm)
    exact sl2_isSl2Triple.1 HH
  have hall : Subgroup.closure (Set.range fun β ↦ π (q β)) = ⊤ := by
    apply Subgroup.map_injective (f := w.toMonoidHom) w.injective
    rw [MonoidHom.map_closure, ← Set.range_comp,
      Subgroup.map_top_of_surjective _ w.surjective]
    have hfun : w.toMonoidHom ∘ (fun β ↦ π (q β)) =
        RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) := by
      funext β
      exact hw β
    rw [hfun]
    exact typeBRankOne_rootReflections_generate (IsKilling.rootSystem a)
  refine ⟨hq2, hqne, ?_⟩
  apply top_unique
  rw [← hall]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨β, rfl⟩
  change π (q β) ∈ Subgroup.closure ({π (q α)} : Set (Ñ ⧸ D̃))
  let H := Subgroup.closure ({π (q α)} : Set (Ñ ⧸ D̃))
  have hmem : π (q α) ∈ H := Subgroup.subset_closure (Set.mem_singleton _)
  rcases typeBRankOne_original_rootRotation_sign C θ hs hi B a φ rot hR eB hproj α β with Hrot | Hrot
  · have Hq : q β = q α := Subtype.ext (by rw [hq, hq, Hrot])
    rwa [Hq]
  · have Hinv : rot α (-(Real.pi / 2)) = (rot α (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hrot.2.2.1, neg_add_cancel, hrot.2.1]
    have Hq : q β = (q α)⁻¹ := Subtype.ext (by
      rw [hq, Subgroup.coe_inv, hq, Hrot, Hinv]
      rfl)
    rw [Hq, map_inv]
    exact H.inv_mem hmem

end OriginalRankOneGeometry

end Langlands.RealCoveringGroups
