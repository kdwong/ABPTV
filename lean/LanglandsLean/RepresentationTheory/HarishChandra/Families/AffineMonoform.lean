import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationSpectrum
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.TransportTorsionTests
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MinimalMonoform

/-! # Monoformness from relative exponents at generic points -/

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

attribute [local instance] PairInduction.additive

variable [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {ω : ℂ}

set_option quotPrecheck false
local notation "I₀" => (induction A.r (ν 0) τ d P e.i A.j)
local notation "ε₀" => (compact_evaluation P e.i A.j A.r (ν 0) τ d)
local notation "χ" => (ν 0 a + halfTrace A.r (A.t a) + ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3000000 in
/-- A spectral hypothesis only on ordinary relative exponents in the moving family.

Blueprint: harish_chandra.affine_leading
-/
theorem IsCompactFamily.affine_leading [(joint τ d).IsIrreducible]
    (hτ : IsGKModule Q τ d)
    (h₀ : ∀ k Z, ν 0 (Q.adjoint k Z) = ν 0 Z) (h₀' : ∀ U, ν 0 (Q.embedding U) = 0)
    (hω : ∀ v, d a v = ω • v)
    (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hz : power (d '' M) 1 ≠ ⊤)
    {ι : Type*} [Countable ι] (r s : ι → ℂ)
    (hr : ∀ k (t : ℝ), 0 ≤ t → χ - t ≠ r k)
    {D : Set ℂ} (hD : ¬D.Countable)
    (ho : ∀ z ∈ D, ∀ (μ : ℂ) (f : Dual ℂ V), (∃ v, q v = 0 ∧ f v ≠ 0) →
      (∀ Y v, q v = 0 → f (σ z (i Y) v) = 0) →
      (∀ v, q v = 0 → f (σ z (e.b a) v) = μ • f v) → ∃ k, μ = r k + z * s k)
    (hg : ∀ z, IsFinitelyGeneratedLieAction
      ((induction A.r (ν z) τ d P e.i A.j).differential.comp i)) :
    IsMonoform (I₀).obj.ρ ∧
    IsLeadingQuotient ((I₀).differential (e.b a))
      ((I₀).differential '' (A.positiveDirections a ∪ e.b '' M)) χ (LinearMap.ker (ε₀).toLinearMap) := by
  have hgen (z) : IsFinitelyGeneratedLieAction ((σ z).comp i) := by
    obtain ⟨α,_⟩ := h.equiv A.sum z
    exact lie_generation_of_embedding (hg z) α.toLinearMap α.injective fun X v ↦
      α.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr (i X))) v
  have hx := h.evaluation_spectrum hν i hI hH M hc hi r s hr hD ho (hgen 0)
    (fun z _ ↦ hgen z)
  have hp : power (Set.range ((I₀).differential.comp i)) =
      power ((I₀).differential '' (A.positiveDirections a ∪ e.b '' M)) := by
    apply power_eq_of_span
    have hh := congrArg (Submodule.map (I₀).differential.toLinearMap) hi
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hh
    exact hh
  obtain ⟨α,he⟩ := h.equiv A.sum 0
  have ha (X v) : α.toLinearMap (σ 0 X v) = (I₀).differential X (α.toLinearMap v) :=
    α.toIntertwiningMap.isIntertwining _ _ (FreeMonoid.of (.inr X)) v
  have htests : ∀ f ∈ torsion ((I₀).differential '' (A.positiveDirections a ∪ e.b '' M)),
      ∃ p : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → p.eval (χ - t) ≠ 0) ∧
        ∀ v, ε₀ v = 0 → f (Polynomial.aeval ((I₀).differential (e.b a)) p v) = 0 := by
    intro f hf
    apply transport_torsion_tests (σ := (σ 0).comp i) (δ := (I₀).differential.comp i)
      (q := q.toLinearMap) (r := (ε₀).toLinearMap) α.toLinearMap α.surjective
      (fun Y ↦ ha (i Y)) (ha (e.b a)) he hx f
    rw [mem_torsion,hp]
    exact hf
  refine ⟨minimal_monoform A (ν 0) hτ h₀ h₀' hω M hM hz i hi (hg 0) htests,?_⟩
  intro t ht f hf he v hv
  obtain ⟨p,hp,h₀⟩ := htests f ⟨1,hf⟩
  have heq := h₀ v hv
  rw [polynomial_weight he] at heq
  exact (smul_eq_zero.mp heq).resolve_left (hp t ht)

set_option maxHeartbeats 3000000 in
/-- A spectral hypothesis only on ordinary relative exponents in the moving family.

Blueprint: harish_chandra.affine_monoform
-/
theorem IsCompactFamily.affine_monoform [(joint τ d).IsIrreducible]
    (hτ : IsGKModule Q τ d)
    (h₀ : ∀ k Z, ν 0 (Q.adjoint k Z) = ν 0 Z) (h₀' : ∀ U, ν 0 (Q.embedding U) = 0)
    (hω : ∀ v, d a v = ω • v)
    (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hz : power (d '' M) 1 ≠ ⊤)
    {ι : Type*} [Countable ι] (r s : ι → ℂ)
    (hr : ∀ k (t : ℝ), 0 ≤ t → χ - t ≠ r k)
    {D : Set ℂ} (hD : ¬D.Countable)
    (ho : ∀ z ∈ D, ∀ (μ : ℂ) (f : Dual ℂ V), (∃ v, q v = 0 ∧ f v ≠ 0) →
      (∀ Y v, q v = 0 → f (σ z (i Y) v) = 0) →
      (∀ v, q v = 0 → f (σ z (e.b a) v) = μ • f v) → ∃ k, μ = r k + z * s k)
    (hg : ∀ z, IsFinitelyGeneratedLieAction
      ((induction A.r (ν z) τ d P e.i A.j).differential.comp i)) :
    IsMonoform (I₀).obj.ρ :=
  (h.affine_leading hν i hI hH M hc hi hτ h₀ h₀' hω hM hz r s hr hD ho hg).1

end Langlands.HarishChandra.Parabolic
