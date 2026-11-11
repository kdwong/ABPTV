import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSubalgebraNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCorootTracePositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactReflectionPositiveTranslate

/-!
# The original compact normalizer gives a positive translate

The original regular centralizer identity supplies nonvanishing on the
actual normalizer orbit. The original faithful trace supplies strict
coroot positivity. The actual represented root reflections and original
compact normalizer then supply the positive translate.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra
open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalCompactPositiveRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- An original nonzero ordinary root cannot vanish on a normalizer
translate of the original element with the prescribed Cartan centralizer.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem root_value_ne_zero_on_regular_normalizer_translate
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L)
    (hab : ∀ X Y : a, ⁅(X : L), (Y : L)⁆ = 0)
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (A : L ≃ₗ⁅ℝ⁆ L) (hA : a.map A.toLieHom = a)
    (α : a →ₗ[ℝ] ℝ) (hα : α ≠ 0) (E : L) (hE : E ≠ 0)
    (hroot : ∀ X : a, ⁅(X : L), E⁆ = α X • E) :
    α ((A.ofSubalgebras a a hA) H) ≠ 0 := by
  intro hz
  have hcentral : ⁅A (H : L), E⁆ = 0 := by
    have h := hroot ((A.ofSubalgebras a a hA) H)
    rw [hz, zero_smul] at h
    change ⁅A (H : L), E⁆ = 0 at h
    exact h
  have hpre : A.symm E ∈ a := (hH _).mp (by
    apply A.injective
    rw [A.toLieHom.map_lie, map_zero]
    change ⁅A (H : L), A (A.symm E)⁆ = 0
    rw [A.apply_symm_apply]
    exact hcentral)
  have hEa : E ∈ a := by
    rw [← hA]
    exact ⟨A.symm E, hpre, A.apply_symm_apply E⟩
  apply hα
  ext X
  have hzero : α X • E = 0 := (hroot X).symm.trans (hab X ⟨E, hEa⟩)
  exact (smul_eq_zero.mp hzero).resolve_right hE

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The original compact normalizer gives a positive translate using the
original trace root data and original represented reflections. Coroot
positivity and orbit regularity are derived conclusions in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactNormalizer_positive_translate_of_trace_root_data
    {EG G Φ : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (K : Subgroup G) [CompactSpace K]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    (hab : ∀ X Y : a,
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), (Y : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆ = 0)
    (hAd : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      Continuous (fun g : G ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) g X))
    {n : ℕ} (D : GroupLieAlgebra 𝓘(ℝ, EG) G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hD : Function.Injective D)
    (α : Φ → a →ₗ[ℝ] ℝ)
    (E F : Φ → GroupLieAlgebra 𝓘(ℝ, EG) G) (Hα : Φ → a)
    (hE : ∀ i, E i ≠ 0) (hEF : ∀ i, ⁅E i, F i⁆ = (Hα i : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (htranspose : ∀ i, D (F i) = (D (E i))ᵀ)
    (hroot : ∀ i (X : a),
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), E i⁆ = α i X • E i)
    (r : Φ → K)
    (hreflection : ∀ i (X : a),
      LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) (r i : G)
          (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
        (X : GroupLieAlgebra 𝓘(ℝ, EG) G) - α i X •
          (Hα i : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (H₀ : a) (hpositive : ∀ i, 0 < α i H₀)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a) :
    ∃ u : ↥(K ⊓ realLieSubalgebraNormalizer a),
      ∀ i, 0 < α i (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a u.property.2) H) := by
  let I := 𝓘(ℝ, EG)
  let L := GroupLieAlgebra I G
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ EG)
  let : FiniteDimensional ℝ a := inferInstanceAs (FiniteDimensional ℝ a.toSubmodule)
  let : IsTopologicalAddGroup a := inferInstanceAs (IsTopologicalAddGroup a.toSubmodule)
  let : ContinuousSMul ℝ a := inferInstanceAs (ContinuousSMul ℝ a.toSubmodule)
  let : T2Space a := inferInstanceAs (T2Space a.toSubmodule)
  let N := K ⊓ realLieSubalgebraNormalizer a
  obtain ⟨hN, σ, hσpoint, hσ⟩ := exists_compact_realNormalizer_action K a hAd
  let : CompactSpace N := hN
  obtain ⟨q, _, hq⟩ := exists_positive_coroot_trace_functional D hD a α E F Hα
    hE hEF htranspose hroot H₀ hpositive
  have hrmem (i : Φ) : (r i : G) ∈ realLieSubalgebraNormalizer a := by
    apply (mem_realLieSubalgebraNormalizer_iff a (r i : G)).mpr
    intro X
    rw [hreflection]
    exact a.sub_mem X.property (a.smul_mem _ (Hα i).property)
  let rN (i : Φ) : N := ⟨(r i : G), (r i).property, hrmem i⟩
  have hreflection (i : Φ) (X : a) : σ (rN i) X = X - α i X • Hα i := by
    apply Subtype.ext
    rw [hσpoint]
    exact hreflection i X
  have hregular (u : N) (i : Φ) : α i (σ u H) ≠ 0 := by
    have hα : α i ≠ 0 := by
      intro hz
      have hp := hpositive i
      rw [hz, LinearMap.zero_apply] at hp
      exact (lt_irrefl 0) hp
    have hpoint : σ u H =
        ((LieGroups.lieAdjointEquiv (I := I) (u : G)).ofSubalgebras
          a a u.property.2) H := Subtype.ext (hσpoint u H)
    rw [hpoint]
    exact root_value_ne_zero_on_regular_normalizer_translate a hab H hH
      (LieGroups.lieAdjointEquiv (I := I) (u : G)) u.property.2
      (α i) hα (E i) (hE i) (hroot i)
  obtain ⟨u, hu⟩ := exists_positive_translate_of_compact_reflections
    σ hσ α Hα q hq (fun i ↦ ⟨rN i, hreflection i⟩) H hregular
  refine ⟨u, ?_⟩
  intro i
  have hpoint : σ u H =
      ((LieGroups.lieAdjointEquiv (I := I) (u : G)).ofSubalgebras
        a a u.property.2) H := Subtype.ext (hσpoint u H)
  simpa only [hpoint] using hu i

end Langlands.RealCoveringGroups
