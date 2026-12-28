import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraSubquotients

/-! # Exactness of the multiplicity spaces of a reductive group -/

namespace Langlands.RealCoveringGroups.ComplexAffineGroup

open Representation

variable {K V W Z T : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup T] [Module ℂ T]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {π : Representation ℂ K Z}

/-- For a semisimple middle term, applying a multiplicity functor preserves surjections. -/
theorem surjective_postcomp (μ : Representation ℂ K T)
    (h : τ.IsSemisimpleRepresentation) (p : τ.IntertwiningMap π) (hp : Function.Surjective p) :
    Function.Surjective (IntertwiningMap.llcomp μ τ π p) := by
  intro a
  obtain ⟨b, hb⟩ := exists_intertwining_lift_of_semisimple h p hp a
  exact ⟨b, DFunLike.ext _ _ hb⟩

theorem FiniteMultiplicities.of_surjective (h : G.FiniteMultiplicities τ)
    (hs : τ.IsSemisimpleRepresentation) (p : τ.IntertwiningMap π) (hp : Function.Surjective p) :
    G.FiniteMultiplicities π := by
  intro U _ _ _ μ hμ hi
  have := h U μ hμ hi
  exact Module.Finite.of_surjective _ (surjective_postcomp μ hs p hp)

/-- Applying the multiplicity functor to a kernel preserves the kernel. -/
theorem exact_postcomp (μ : Representation ℂ K T)
    (i : ρ.IntertwiningMap τ) (p : τ.IntertwiningMap π)
    (hi : Function.Injective i) (he : Function.Exact i p) :
    Function.Exact (IntertwiningMap.llcomp μ ρ τ i) (IntertwiningMap.llcomp μ τ π p) := by
  intro a
  constructor
  · intro ha
    obtain ⟨s, hs⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    have e (v : T) : i (s (a v)) = a v := by
      obtain ⟨x, hx⟩ := (he (a v)).mp (DFunLike.congr_fun ha v)
      have es : s (i x) = x := DFunLike.congr_fun hs x
      rw [← hx, es]
    refine ⟨⟨s.comp a.toLinearMap, fun k ↦ LinearMap.ext fun v ↦ hi ?_⟩, DFunLike.ext _ _ e⟩
    change i (s (a (μ k v))) = i (ρ k (s (a v)))
    rw [e, a.isIntertwining, i.isIntertwining, e]
  · rintro ⟨b, rfl⟩
    exact DFunLike.ext _ _ fun v ↦ he.apply_apply_eq_zero (b v)

theorem FiniteMultiplicities.extension (h₁ : G.FiniteMultiplicities ρ)
    (h₃ : G.FiniteMultiplicities π) (hs : τ.IsSemisimpleRepresentation)
    (i : ρ.IntertwiningMap τ) (p : τ.IntertwiningMap π)
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : Function.Exact i p) :
    G.FiniteMultiplicities τ := by
  intro U _ _ _ μ hμ hirr
  have := h₁ U μ hμ hirr
  have := h₃ U μ hμ hirr
  exact Module.Finite.of_exact (exact_postcomp μ i p hi he) (surjective_postcomp μ hs p hp)

end Langlands.RealCoveringGroups.ComplexAffineGroup
