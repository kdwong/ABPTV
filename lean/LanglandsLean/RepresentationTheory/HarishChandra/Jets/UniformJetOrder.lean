import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.SpanningGrading
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.DepthOfEmbedding
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum

/-! # A uniform order for division by arbitrary powers of the parameter -/

noncomputable section

open Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W u : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRing u] [LieAlgebra ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V} {δ : u →ₗ⁅ℂ⁆ End ℂ W}
  {A : End ℂ V} {B : End ℂ W}
variable [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {R : Set u} {S : Finset ℝ} {T : End ℂ W}

set_option maxHeartbeats 1350000 in
/-- The bound is independent of the power of the parameter dividing a section.

Blueprint: harish_chandra.uniform_jet_order
-/
theorem uniform_jet_order (hg : IsFinitelyGeneratedLieAction σ)
    (hr : Submodule.span ℂ R = ⊤)
    (h : ∀ Y ∈ R, ∃ t ∈ S, ∀ w, B (δ Y w) - δ Y (B w) = (t : ℂ) • δ Y w)
    {ε : ℝ} (hS : ∀ t ∈ S, ε ≤ t) (he : 0 < ε)
    (hT : Function.Injective T) (hδ : ∀ Y w, T (δ Y w) = δ Y (T w))
    (hc : ∀ w, T (B w) = B (T w)) (e : W →ₗ[ℂ] V)
    (hs : Function.Surjective e) (h₀ : ∀ w, e w = 0 ↔ ∃ y, T y = w)
    (hσ : ∀ Y w, e (δ Y w) = σ Y (e w)) (hA : ∀ w, e (B w) = A (e w)) (j : ℕ) :
    ∃ d : ℕ, ∀ (m : ℕ) (y : W), (T ^ m) y ∈ power (Set.range δ) d →
      e y ∈ power (Set.range σ) j := by
  classical
  have hV := grading_image h e hs hσ hA
  have := finite_truncation σ hg 1
  have := finite_truncation σ hg j
  obtain ⟨p,hp,hp'⟩ := quotient_polynomial (stable_spanning hV hr 1)
  obtain ⟨q,hq,hq'⟩ := quotient_polynomial (stable_spanning hV hr j)
  obtain ⟨b,hb⟩ := (p.roots.toFinset.finite_toSet.image Complex.re).bddBelow
  obtain ⟨c,hc'⟩ := (q.roots.toFinset.finite_toSet.image Complex.re).bddAbove
  have hb' (z : ℂ) (hz : z.re < b) : p.eval z ≠ 0 :=
    fun h ↦ hz.not_ge (hb ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h),rfl⟩)
  have hq'' (z : ℂ) (hz : c < z.re) : q.eval z ≠ 0 :=
    fun h ↦ hz.not_ge (hc' ⟨z,Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h),rfl⟩)
  obtain ⟨d,hd⟩ := exists_nat_gt ((c-b)/ε)
  have hd' : c < b + d * ε := by linarith [(div_lt_iff₀ he).mp hd]
  refine ⟨d,fun m y hy ↦ ?_⟩
  let L := LinearMap.range (T ^ (m+1))
  obtain ⟨τ,D,hτ,hD⟩ := quotient_actions L (fun Y ↦ parameter_stable (hδ Y) (m+1))
    (parameter_stable hc (m+1))
  have hk (w) : L.mkQ w = 0 ↔ ∃ y, (T ^ (m+1)) y = w := Submodule.Quotient.mk_eq_zero _
  have hm (w) : L.mkQ ((T ^ (m+1)) w) = 0 := (hk _).mpr ⟨w,rfl⟩
  obtain ⟨i,hi,hι,_,hi'⟩ := top_coefficient hT e hs h₀ m L.mkQ hk
  have hfg := jet_generation hg hδ e hs h₀ hσ (m+1) L.mkQ L.mkQ_surjective hm hτ
  have hW := grading_image h L.mkQ L.mkQ_surjective hτ hD
  have hP := jet_polynomial (stable_spanning h hr 1) hδ hc e hs h₀ hσ hA
    (m+1) L.mkQ L.mkQ_surjective hm hτ hD hp'
  have hp'' (z : ℂ) (hz : z.re < b) : (p ^ (m+1)).eval z ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (hb' z hz)
  refine depth_of_embedding hfg i hi (fun Y ↦ hi' _ _ _ (hδ Y) (hσ Y) (hτ Y))
    (hi' B A D hc hA hD) (spanning_operators τ hr) (graded_operators hW) hS he
    hP hp'' (stable_spanning hV hr j) hq' hq'' hd' (e y) ?_
  rw [hι]
  exact map_power_range_le (X := δ) (Y := τ) hτ d (Submodule.mem_map_of_mem hy)

end Langlands.HarishChandra.Jacquet
