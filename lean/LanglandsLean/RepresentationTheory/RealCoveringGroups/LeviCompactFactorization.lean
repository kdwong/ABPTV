import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Restriction of the Borel and compact factors to the Levi subgroup -/

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- If the compact intersection of the parabolic is contained in the Levi,
the original smooth Borel and compact factors restrict to smooth factors
in the Levi, with the given immersed Lie structures on the intersections.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_smooth_leviBorelCompactFactors
    {G EG HG EL HL ED HD EM HM : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {IL : ModelWithCorners ℝ EL HL}
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
    {ID : ModelWithCorners ℝ ED HD}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    (B P L K : Subgroup G) [ChartedSpace HL L]
    [ChartedSpace HD ↥(B ⊓ L)] [ChartedSpace HM ↥(L ⊓ K)]
    (hBP : B ≤ P) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    (hL : ContMDiff IL IG ∞ (L.subtype : L → G))
    (hD : Manifold.IsImmersion ID IG ∞ ((B ⊓ L).subtype : ↥(B ⊓ L) → G))
    (hM : Manifold.IsImmersion IM IG ∞ ((L ⊓ K).subtype : ↥(L ⊓ K) → G))
    (b k : G → G) (hb : ∀ g, b g ∈ B) (hk : ∀ g, k g ∈ K)
    (hbsm : ContMDiff IG IG ∞ b) (hksm : ContMDiff IG IG ∞ k)
    (hprod : ∀ g, b g * k g = g) :
    ∃ (bL : L → ↥(B ⊓ L)) (kL : L → ↥(L ⊓ K)),
      ContMDiff IL ID ∞ bL ∧ ContMDiff IL IM ∞ kL ∧
      (∀ l, (bL l : G) = b l) ∧ (∀ l, (kL l : G) = k l) ∧
      ∀ l, (bL l : G) * (kL l : G) = l := by
  have hkL (l : L) : k l ∈ L := by
    apply hPK
    refine ⟨?_, hk l⟩
    have he : (b l)⁻¹ * (l : G) = k l := calc
      _ = (b l)⁻¹ * (b l * k l) := congrArg ((b l)⁻¹ * ·) (hprod l).symm
      _ = k l := inv_mul_cancel_left _ _
    rw [← he]
    exact P.mul_mem (P.inv_mem (hBP (hb l))) (hLP l.property)
  have hbL (l : L) : b l ∈ L := by
    have he : (l : G) * (k l)⁻¹ = b l := calc
      _ = (b l * k l) * (k l)⁻¹ := congrArg (· * (k l)⁻¹) (hprod l).symm
      _ = b l := mul_inv_cancel_right _ _
    rw [← he]
    exact L.mul_mem l.property (L.inv_mem (hkL l))
  let bL (l : L) : ↥(B ⊓ L) := ⟨b l, hb l, hbL l⟩
  let kL (l : L) : ↥(L ⊓ K) := ⟨k l, hkL l, hk l⟩
  refine ⟨bL, kL, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun l ↦ hprod l⟩
  · exact (ContMDiff.iff_comp_isImmersion hD).mpr
      ⟨(hbsm.comp hL).continuous.subtype_mk _, hbsm.comp hL⟩
  · exact (ContMDiff.iff_comp_isImmersion hM).mpr
      ⟨(hksm.comp hL).continuous.subtype_mk _, hksm.comp hL⟩

/-- The smooth product factors restrict to the Levi when the two inherited
intersection inclusions are smooth and have injective differential.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_smooth_leviBorelCompactFactors_of_injective_mfderiv
    {G EG EL ED EM : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [ChartedSpace EG G]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [CompleteSpace ED]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    (B P L K : Subgroup G) [ChartedSpace EL L]
    [ChartedSpace ED ↥(B ⊓ L)] [ChartedSpace EM ↥(L ⊓ K)]
    (hBP : B ≤ P) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    (hL : ContMDiff 𝓘(ℝ, EL) 𝓘(ℝ, EG) ∞ (L.subtype : L → G))
    (hD : ContMDiff 𝓘(ℝ, ED) 𝓘(ℝ, EG) ∞ (B ⊓ L).subtype)
    (hDi : ∀ x : ↥(B ⊓ L), Function.Injective (mfderiv 𝓘(ℝ, ED) 𝓘(ℝ, EG) (B ⊓ L).subtype x))
    (hM : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EG) ∞ (L ⊓ K).subtype)
    (hMi : ∀ x : ↥(L ⊓ K), Function.Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EG) (L ⊓ K).subtype x))
    (b k : G → G) (hb : ∀ g, b g ∈ B) (hk : ∀ g, k g ∈ K)
    (hbsm : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ b) (hksm : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ k)
    (hprod : ∀ g, b g * k g = g) :
    ∃ (bL : L → ↥(B ⊓ L)) (kL : L → ↥(L ⊓ K)),
      ContMDiff 𝓘(ℝ, EL) 𝓘(ℝ, ED) ∞ bL ∧ ContMDiff 𝓘(ℝ, EL) 𝓘(ℝ, EM) ∞ kL ∧
      (∀ l, (bL l : G) = b l) ∧ (∀ l, (kL l : G) = k l) ∧
      ∀ l, (bL l : G) * (kL l : G) = l := by
  have hkL (l : L) : k l ∈ L := by
    apply hPK
    refine ⟨?_, hk l⟩
    have he : (b l)⁻¹ * (l : G) = k l := calc
      _ = (b l)⁻¹ * (b l * k l) := congrArg ((b l)⁻¹ * ·) (hprod l).symm
      _ = k l := inv_mul_cancel_left _ _
    rw [← he]
    exact P.mul_mem (P.inv_mem (hBP (hb l))) (hLP l.property)
  have hbL (l : L) : b l ∈ L := by
    have he : (l : G) * (k l)⁻¹ = b l := calc
      _ = (b l * k l) * (k l)⁻¹ := congrArg (· * (k l)⁻¹) (hprod l).symm
      _ = b l := mul_inv_cancel_right _ _
    rw [← he]
    exact L.mul_mem l.property (L.inv_mem (hkL l))
  let bL (l : L) : ↥(B ⊓ L) := ⟨b l, hb l, hbL l⟩
  let kL (l : L) : ↥(L ⊓ K) := ⟨k l, hkL l, hk l⟩
  refine ⟨bL, kL, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun l ↦ hprod l⟩
  · intro l
    exact contMDiffAt_of_comp_of_injective_mfderiv hD.contMDiffAt (hDi (bL l))
      ((hbsm.comp hL).continuous.subtype_mk _).continuousAt (hbsm.comp hL).contMDiffAt
  · intro l
    exact contMDiffAt_of_comp_of_injective_mfderiv hM.contMDiffAt (hMi (kL l))
      ((hksm.comp hL).continuous.subtype_mk _).continuousAt (hksm.comp hL).contMDiffAt

end Langlands.RealCoveringGroups
