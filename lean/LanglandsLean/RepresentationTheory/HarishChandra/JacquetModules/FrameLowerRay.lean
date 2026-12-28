import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularFrame
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventRelative
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeLowerRay
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.TransposeWeight

/-! # Obtaining ordinary exponents from a regular frame -/

open MeasureTheory Langlands.RealCoveringGroups

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

open Filter Set Topology

variable {L : Type*} [TopologicalSpace L]

variable [DecidableEq J] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {r : R →ₐ[ℂ] C(L,ℂ)} {e : L} {D : J → Derivation ℂ R R}
  {F : V →ₗ[ℂ] R} {A : End ℂ V} {B : J → End ℂ V} {α : J → ℝ}


attribute [local instance 100] LieRing.ofAssociativeRing

variable [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
  {Y S u : Type*} [AddCommGroup Y] [Module ℂ Y]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {τ : u →ₗ⁅ℂ⁆ End ℂ Y} {C : End ℂ Y} {T : S → End ℂ Y} {χ : ℂ}

set_option maxHeartbeats 1400000 in
/-- A regular realization gives an exponent on the same lower ray in
the ordinary quotient of the contragredient.

Blueprint: harish_chandra.frame_lower_ray
-/
theorem RegularFrame.lower_ray (h : RegularFrame r e D F A B)
    (h₀ : Algebra.FiniteType ℂ R) (hc : ∀ f, ∃ g, r g = star (r f))
    (hs : ∀ a b : L, a ≠ b → ∃ f, r f a ≠ r f b)
    (hd : CompactDirections r e D)
    (μ : Measure L) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {p : Seminorm ℂ R} (hp : ∀ f, p f = ‖r f‖)
    {m : Dual ℂ R} (hm : ∀ f, m f = ∫ k, r f k ∂μ)
    (hm₀ : ∀ j f, m (D j f) = 0)
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v)
    (q : Dual ℂ V) (hq : q ≠ 0) (he : ∀ v, r (F v) e = q v) (hz : ∀ v, q (A v) = 0)
    (j : Y →ₗ[ℂ] Dual ℂ V) (hi : Function.Injective j)
    (hw : ∀ f, ∃ y, j y = coefficientAverage m F f)
    (hC : ∀ y, j (C y - χ • y) = (j y).comp A)
    (ht : ∀ s, ∃ i, 0 < α i ∧ ∀ y, j (T s y) = -(j y).comp (B i))
    (hT : Submodule.span ℂ (Set.range τ) = Submodule.span ℂ (Set.range T))
    (hg : IsFinitelyGeneratedLieAction τ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ g : Dual ℂ Y, g ≠ 0 ∧
      (∀ w ∈ power (Set.range τ) 1, g w = 0) ∧ ∀ w, g (C w) = (χ - t) • g w := by
  obtain ⟨ha,⟨a,ha₀,ha'⟩,hl⟩ := h.estimates h₀ hc hs hd μ hp hm hB
  let U := (LinearMap.range (coefficientAverage m F)).comap j
  have hq' (v) : ‖q v‖ ≤ graphSeminorm (p.comp F) B v := by
    refine le_trans ?_ (graph_majorant (p.comp F) B v)
    rw [← he,Seminorm.comp_apply,hp]
    exact (r _).norm_coe_le_norm e
  have hu (ε : ℝ) (hε : 0 < ε) :
      ∃ y ∈ U, ∀ v, ‖q v - j y v‖ ≤ ε * graphSeminorm (p.comp F) B v := by
    obtain ⟨f,hf⟩ := hl ε hε
    obtain ⟨y,hy⟩ := hw f
    exact ⟨y,⟨f,hy.symm⟩,fun v ↦ by rw [hy,← he]; exact hf v⟩
  have hbound (y) (hy : y ∈ U) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ v, ‖j y v‖ ≤ c * (p.comp F) v := by
    obtain ⟨f,hf⟩ := hy
    refine ⟨‖r f‖,norm_nonneg _,fun v ↦ ?_⟩
    rw [← hf,Seminorm.comp_apply,hp]
    change ‖m (f * F v)‖ ≤ _
    rw [hm,map_mul]
    have hh := norm_integral_le_of_norm_le_const (μ := μ)
      (Eventually.of_forall (r f * r (F v)).norm_coe_le_norm)
    simp [Measure.real] at hh
    exact hh.trans (norm_mul_le _ _)
  choose i hi' hti using ht
  have ht' (s) : ∃ k, 0 < α k ∧ ∀ y ∈ U, j (T s y) = -(j y).comp (B k) :=
    ⟨i s,hi' s,fun y _ ↦ hti s y⟩
  obtain ⟨f,hf,hf',hf''⟩ := resolvent_relative (p := p.comp F) ha₀ ha hα hB ha'
    q hq hz hq' j U hu hbound (fun y _ ↦ hC y) ht'
  refine relative_lower_ray hT hg (fun s ↦ ⟨α (i s),(hi' s).le,
    transpose_weight hi hC (hti s) (hB (i s))⟩) U ?_ ?_ f hf hf' hf''
  · obtain ⟨_,_,_,h₁⟩ := h.transverse
    intro s
    exact transpose_stability hm₀ (h₁ (i s)) (-1) 0 (fun y ↦ by
      simp only [neg_smul,one_smul,zero_smul,add_zero,hti])
  · obtain ⟨_,_,_,_,h₁⟩ := h.grading
    refine transpose_stability hm₀ h₁ 1 χ (fun y ↦ ?_)
    have he' := hC y
    rw [map_sub,map_smul,sub_eq_iff_eq_add] at he'
    rwa [one_smul]

end Langlands.HarishChandra.Jacquet
