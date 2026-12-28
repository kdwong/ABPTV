import LanglandsLean.RepresentationTheory.HarishChandra.Duality.FinitePart
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Seminorm

/-! # Restriction of regular functions to a compact form -/

noncomputable section

open MeasureTheory Set Filter Topology Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {L K : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]
  [Group K] {G : ComplexAffineGroup K} (a : L →* K)
  (c : ∀ f : G.Coord, Continuous (fun k ↦ G.point (a k) f))

/-- Restriction to the compact group.

Blueprint: harish_chandra.compact_real_restriction
-/
def compactRestriction : G.Coord →ₐ[ℂ] C(L,ℂ) where
  toFun f := ⟨_,c f⟩
  map_zero' := ContinuousMap.ext fun k ↦ map_zero (G.point (a k))
  map_one' := ContinuousMap.ext fun k ↦ map_one (G.point (a k))
  map_add' f g := ContinuousMap.ext fun k ↦ map_add (G.point (a k)) f g
  map_mul' f g := ContinuousMap.ext fun k ↦ map_mul (G.point (a k)) f g
  commutes' z := ContinuousMap.ext fun k ↦ (G.point (a k)).commutes z

/-- The uniform seminorm on restricted regular functions.

Blueprint: harish_chandra.compact_real_restriction
-/
def compactSup : Seminorm ℂ G.Coord :=
  Seminorm.of (fun f ↦ ‖compactRestriction a c f‖)
    (fun f g ↦ by rw [map_add]; exact norm_add_le _ _)
    (fun z f ↦ by rw [map_smul,norm_smul])

/-- The supremum is bounded by every uniform nonnegative bound.

Blueprint: harish_chandra.compact_restriction_bounds
-/
theorem compactSup_le (f : G.Coord) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ k, ‖G.point (a k) f‖ ≤ b) : compactSup a c f ≤ b :=
  (ContinuousMap.norm_le _ hb).mpr hf

/-- Pointwise estimate for the compact seminorm.

Blueprint: harish_chandra.compact_restriction_bounds
-/
theorem compactSup_point (f : G.Coord) (k : L) :
    ‖G.point (a k) f‖ ≤ compactSup a c f := (compactRestriction a c f).norm_coe_le_norm k

/-- Estimate on the unit.

Blueprint: harish_chandra.compact_restriction_bounds
-/
theorem compactSup_one : compactSup a c 1 ≤ 1 :=
  compactSup_le a c _ zero_le_one (by simp)

/-- The supremum is submultiplicative.

Blueprint: harish_chandra.compact_restriction_bounds
-/
theorem compactSup_mul (f g : G.Coord) :
    compactSup a c (f*g) ≤ compactSup a c f * compactSup a c g := by
  change ‖compactRestriction a c (f*g)‖ ≤ _
  rw [map_mul]
  exact norm_mul_le _ _

omit [CompactSpace L] in
/-- Injectivity implies separation by restricted coordinates.

Blueprint: harish_chandra.compact_restriction_bounds
-/
theorem compact_separates (ha : Function.Injective a) (k l : L) (hne : k ≠ l) :
    ∃ f, compactRestriction a c f k ≠ compactRestriction a c f l := by
  by_contra! h
  exact hne (ha (G.point.injective (AlgHom.ext h)))

variable [MeasurableSpace L] [BorelSpace L] (μ : Measure L)

/-- Integration of a regular function on a compact group.

Blueprint: harish_chandra.compact_real_restriction
-/
def compactMean [IsFiniteMeasure μ] : Dual ℂ G.Coord where
  toFun f := ∫ k, G.point (a k) f ∂μ
  map_add' f g := by
    simp only [map_add]
    exact integral_add ((c f).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((c g).integrable_of_hasCompactSupport (.of_compactSpace _))
  map_smul' z f := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,integral_const_mul]

/-- For probability measure, the mean is bounded by the uniform seminorm.

Blueprint: harish_chandra.compact_restriction_bounds
-/
theorem compactMean_le [IsProbabilityMeasure μ] (f : G.Coord) :
    ‖compactMean a c μ f‖ ≤ compactSup a c f := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall (compactSup_point a c f))
  simp [Measure.real] at h
  exact h

end Langlands.HarishChandra.Jacquet
