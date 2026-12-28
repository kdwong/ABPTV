import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.GenericOpposite
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftedGrading
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots

/-! # Relative ordinary exponents in the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p}
  {ν : ℂ → LieCharacter ℂ l}

  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  {a : l}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ b : Dual ℂ ℂ, ∀ t, ν t Y - ν 0 Y = b t)

open Jacquet

variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  (i : u →ₗ⁅ℂ⁆ g) {H₀ : g} {S₀ : Finset g} {S : Submodule ℂ g}
  (hI : Osborne.IsIwasawa P i S H₀ S₀) (hH : ∃ Y, A.j Y = H₀)
  (M : Set l) (hc : ∀ Y ∈ M, ⁅a,Y⁆ = 0)
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M))

include h hν hI hH hc hi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The strict height is independent of the grading that detects the inducing term.

Blueprint: harish_chandra.evaluation_spectrum
-/
theorem IsCompactFamily.evaluation_spectrum
    {ι : Type*} [Countable ι] (r s : ι → ℂ) {χ : ℂ}
    (hr : ∀ k (t : ℝ), 0 ≤ t → χ - t ≠ r k)
    {D : Set ℂ} (hD : ¬D.Countable)
    (ho : ∀ z ∈ D, ∀ (μ : ℂ) (f : Dual ℂ V), (∃ v, q v = 0 ∧ f v ≠ 0) →
      (∀ Y v, q v = 0 → f (σ z (i Y) v) = 0) →
      (∀ v, q v = 0 → f (σ z (e.b a) v) = μ • f v) → ∃ k, μ = r k + z * s k)
    (hg : IsFinitelyGeneratedLieAction ((σ 0).comp i))
    (hfin : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i)) :
    ∀ f ∈ torsion (Set.range ((σ 0).comp i)), ∃ p : Polynomial ℂ,
      (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
      ∀ v, q v = 0 → f (Polynomial.aeval (σ 0 (e.b a)) p v) = 0 := by
  have ha (X z) : σ z X = σ 0 X + z • (σ 1 X - σ 0 X) :=
    LinearMap.ext fun v ↦ h.affine_line hν z X v
  obtain ⟨R,T,hR,hT,h₁⟩ := lifted_grading σ hI.span (height_directions hI)
  have he : ∀ X ∈ A.positiveDirections a ∪ e.b '' M,
      ∃ t : ℝ, 0 ≤ t ∧ ⁅e.b a,X⁆ = (t : ℂ) • X := by
    rintro X (hX | ⟨Y,hY,rfl⟩)
    · obtain ⟨t,ht,he⟩ := A.positive_eigen a X hX
      exact ⟨t,ht.le,he⟩
    exact ⟨0,le_rfl,by rw [← e.b.map_lie,hc Y hY,map_zero,Complex.ofReal_zero,zero_smul]⟩
  obtain ⟨R',T',hR',hT',h₂⟩ := lifted_grading σ hi he
  let U := LinearMap.ker q.toLinearMap
  have hs (z Y) : U ≤ U.comap (σ z (A.j Y)) := by
    intro v hv
    change q v = 0 at hv
    change q (σ z (A.j Y) v) = 0
    rw [h.parabolic,hv,map_zero]
  have hu (Y) : i Y ∈ LinearMap.range A.j.toLinearMap := by
    have hle : Submodule.span ℂ (A.positiveDirections a ∪ e.b '' M) ≤
        LinearMap.range A.j.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro X (⟨X,_,rfl⟩ | ⟨X,_,rfl⟩)
      · exact ⟨X,rfl⟩
      exact ⟨_,A.jt X⟩
    exact hle (hi.le (Submodule.subset_span (Set.mem_range_self Y)))
  refine relative_spectrum (σ := fun z ↦ (σ z).comp i) hg (fun Y ↦ ha (i Y))
    (ha H₀) hR h₁ hT zero_lt_one (ha (e.b a)) hR' h₂ hT' r s hr hD hfin U ?_ ?_ ?_ ho
  · intro z Y
    obtain ⟨Z,hZ⟩ := hu Y
    change A.j Z = i Y at hZ
    change U ≤ U.comap (σ z (i Y))
    rw [← hZ]
    exact hs _ _
  · obtain ⟨Y,hY⟩ := hH
    rw [← hY]
    exact fun z ↦ hs z _
  · rw [← A.jt]
    exact fun z ↦ hs z _

end Langlands.HarishChandra.Parabolic
