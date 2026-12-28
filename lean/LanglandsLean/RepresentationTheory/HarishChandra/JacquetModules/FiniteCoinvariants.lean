import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.FiniteTorsion

/-! # Finite-dimensional quotients by powers of the nilradical -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {u D : Type*} [LieRing u] [LieAlgebra ℂ u] [AddCommGroup D] [Module ℂ D]
  (σ : u →ₗ⁅ℂ⁆ End ℂ D)

/-- A finite generating set over the enveloping algebra spans the first quotient.

Blueprint: harish_chandra.finite_coinvariants
-/
theorem finite_coinvariants (hg : IsFinitelyGeneratedLieAction σ) :
    Module.Finite ℂ (D ⧸ power (Set.range σ) 1) := by
  obtain ⟨S,hs,he⟩ := (lie_generation_iff σ).mp hg
  let U := power (Set.range σ) 1
  let W := Submodule.span ℂ (U.mkQ '' S)
  have hw : W.comap U.mkQ = ⊤ := by
    apply he
    · exact fun x hx ↦ Submodule.subset_span (Set.mem_image_of_mem U.mkQ hx)
    intro X v _
    change U.mkQ (σ X v) ∈ W
    have hz : σ X v ∈ U :=
      apply_mem (Set.mem_range_self X) (show v ∈ power (Set.range σ) 0 from Submodule.mem_top)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz]
    exact W.zero_mem
  refine Module.finite_def.mpr (Submodule.fg_def.mpr ⟨_,hs.image U.mkQ,top_unique ?_⟩)
  intro w _
  obtain ⟨v,rfl⟩ := U.mkQ_surjective w
  exact (show v ∈ W.comap U.mkQ from hw.symm ▸ Submodule.mem_top)

/-- All higher quotients are finite dimensional when the Lie algebra is.

Blueprint: harish_chandra.finite_coinvariants
-/
theorem finite_truncation [Module.Finite ℂ u] (hg : IsFinitelyGeneratedLieAction σ) (j : ℕ) :
    Module.Finite ℂ (D ⧸ power (Set.range σ) j) := by
  have := finite_coinvariants σ hg
  have hl : Submodule.span ℂ (Set.range σ) ≤ LinearMap.range σ.toLinearMap :=
    Submodule.span_le.mpr fun _ hx ↦ hx
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range σ)) :=
    Submodule.finiteDimensional_of_le hl
  exact Submodule.finite_dualAnnihilator_iff.mp (finite_torsion (Set.range σ) j)

end Langlands.HarishChandra.Jacquet
