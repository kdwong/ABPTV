import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinducedPullback
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smoothness of the original equivariant-function pullback

The surjective coinduced equivalence preserves and reflects smoothness
when the original homomorphism is a smooth local diffeomorphism.
-/

noncomputable section

open scoped ContDiff Manifold Topology

namespace Langlands.RealCoveringGroups

/-- The original coinduced pullback preserves and reflects smoothness under
a surjective smooth local diffeomorphism, by its actual local inverse.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_smoothCoinduced_of_surjective_localDiffeomorph
    {Ehat Hhat E H Ghat G V : Type*}
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [TopologicalSpace Hhat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat]
    [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    (p : Ghat →* G) (hp : Function.Surjective p)
    (hd : IsLocalDiffeomorph Ihat I ∞ p) (B : Subgroup G)
    (σ : Representation ℂ B V) :
    ∃ e : Representation.Equiv ((Representation.coind B.subtype σ).comp p)
        (Representation.coind (B.comap p).subtype (σ.comp (p.subgroupComap B))),
      (∀ f x, (e f).val x = f.val (p x)) ∧
      ∀ f, ContMDiff Ihat 𝓘(ℝ, V) ∞ (e f).val ↔ ContMDiff I 𝓘(ℝ, V) ∞ f.val := by
  obtain ⟨e, he⟩ := exists_equiv_coinduced_of_surjective p hp B σ
  refine ⟨e, he, ?_⟩
  intro f
  have hfun : (e f).val = f.val ∘ p := funext (he f)
  rw [hfun]
  constructor
  · intro hf y
    obtain ⟨x, rfl⟩ := hp y
    have hc := hf.contMDiffAt.comp (p x) (hd x).localInverse_contMDiffAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [(hd x).localInverse.open_source.mem_nhds
      (hd x).localInverse_mem_source] with z hz
    simp only [Function.comp_apply, (hd x).localInverse_right_inv hz]
  · intro hf
    exact hf.comp hd.contMDiff

end Langlands.RealCoveringGroups
