import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RealMultipliers
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues

/-! # Nonvanishing on regular sections without a choice of compact type -/

noncomputable section

open MeasureTheory
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.OpenCellFormula

open HarishChandra HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H V E : Type*} [Group K] [Group H] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V] {G : ComplexAffineGroup K} {i : H →* K}
  {τ : Representation ℂ H E}

/-- Multiplication by a left invariant regular scalar function preserves
regular equivariant sections.

Blueprint: unitary_shimura.finite_nonvanishing
-/
theorem mul_section {f : K → E} (hf : IsCompactSection G i τ f)
    {u : K → ℂ} (hr : G.Regular u) (hu : ∀ h k, u (i h * k) = u k) :
    IsCompactSection G i τ (fun k ↦ u k • f k) := by
  obtain ⟨S, hs, hx⟩ := hf.finite
  refine ⟨?_, ⟨S, hs, fun k ↦ S.smul_mem _ (hx k)⟩, ?_⟩
  · intro h k
    simp only [hu, hf.equivariant, map_smul]
  · intro l
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hf.regular l
    exact ⟨a*b, fun k ↦ by simp only [map_mul, ha, hb, map_smul, smul_eq_mul]⟩

variable {X R N F l : Type*} [TopologicalSpace R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace N] [MeasurableSpace N] [OpensMeasurableSpace N] [One N]
  {μ : Measure N} [Measure.IsOpenPosMeasure μ] [LieRing l] [LieAlgebra ℂ l]
  {M : HarishChandraPair H l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {π : Representation ℂ K V}

set_option maxHeartbeats 750000 in
/-- A scalar standard integral is nonzero on regular sections. The
Iwasawa covariance on the open cell is expressed on arbitrary scalar
tests on the Levi module, without requiring smooth values to be finite.

Blueprint: unitary_shimura.finite_nonvanishing
-/
theorem nonzero_on_sections [Nontrivial E] (hτ : IsGKModule M τ d)
    (hπ : G.IsRational π) (q : IntertwiningMap (π.comp i) τ) (hq : Function.Surjective q)
    (hv : ∀ f, IsCompactSection G i τ f → ∃ v, ∀ k, q (π k v) = f k)
    (e : F → (finitePart τ.dual).toSubmodule) (he : Function.Surjective e)
    (a : R → K) (p : C(R, X)) (κ : N → X) (hκ : Topology.IsOpenEmbedding κ)
    (hs : (compactMultipliers G i a p).SeparatesPoints)
    (B : V → F → N → N → ℂ)
    (h₁ : ∀ v f, B v f 1 1 = (e f).val (q v))
    (ht : ∀ n f, ∃ (r : R) (ξ : Module.Dual ℂ E), p r = κ n ∧
      ∀ v, B v f n 1 = ξ (q (π (a r) v)))
    (hc : ∀ v f, Continuous (fun n ↦ B v f n 1))
    (hi : ∀ v f, Integrable (fun n ↦ B v f n 1) μ) :
    ∃ v f, (∫ n, B v f n 1 ∂μ) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨v, h⟩ := hq x
  obtain ⟨b, hb, _⟩ := exists_dual_annihilator hτ ⊥ (x := x) hx
  obtain ⟨f, hf⟩ := he b
  refine nonzero_of_multipliers κ hκ _ hs B v f (hc v f) (hi v f)
    (by rwa [h₁, h, hf]) ?_
  intro u
  obtain ⟨g, hg, hg', hu⟩ := u.property
  have hsec : IsCompactSection G i τ (fun k ↦ q (π k v)) := by
    obtain ⟨S, hS, hs'⟩ := hπ.1 v
    refine ⟨?_, ⟨LinearMap.range (q.toLinearMap.comp S.toSubmodule.subtype), inferInstance,
      fun k ↦ ⟨⟨_, S.apply_mem_toSubmodule k hS⟩, rfl⟩⟩, fun l ↦ hπ.2 v (l.comp q.toLinearMap)⟩
    intro j k
    rw [map_mul, Module.End.mul_apply]
    exact q.isIntertwining _ _ j _
  obtain ⟨w, hw⟩ := hv _ (mul_section hsec hg hg')
  refine ⟨w, fun n ↦ ?_⟩
  obtain ⟨r, ξ, hr, hξ⟩ := ht n f
  rw [hξ, hξ, hw, map_smul, smul_eq_mul, hu, hr]

end Langlands.RealCoveringGroups.OpenCellFormula
