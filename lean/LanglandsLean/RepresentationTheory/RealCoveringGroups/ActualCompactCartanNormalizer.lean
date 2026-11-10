import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanNormalizerAction

/-!
# The actual compact Cartan normalizer

Home node: unitary_shimura.actual_compact_cartan_normalizer.
The normalizer consists of the original group elements whose actual
complex adjoint maps carry the given Lie subalgebra onto itself.
Draft: verification is deferred until the remaining sources are ready.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

local instance actualCompactCartanNormalizerRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]

private theorem adjoint_complex_one (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
    complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (1 : K)) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c X => simp only [complexificationLieEquiv_tmul, LieGroups.lieAdjointEquiv_apply,
      LieGroups.lieAdjoint_one, ContinuousLinearMap.id_apply]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem adjoint_complex_mul (g h : K) (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
    complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (g * h)) z =
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) h) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c X => simp only [complexificationLieEquiv_tmul, LieGroups.lieAdjointEquiv_apply,
      LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem map_eq_iff_mem_of_lieEquiv
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (a : LieSubalgebra ℂ L) (c : L ≃ₗ⁅ℂ⁆ L) :
    a.map c.toLieHom = a ↔ ∀ x, c x ∈ a ↔ x ∈ a := by
  constructor
  · intro h x
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ : c x ∈ a.map c.toLieHom := h.symm ▸ hx
      exact c.injective he ▸ hy
    · intro hx
      exact h ▸ (show c x ∈ a.map c.toLieHom from ⟨x, hx, rfl⟩)
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).mpr hy
    · intro hx
      exact ⟨c.symm x, (h (c.symm x)).mp (by simpa only [c.apply_symm_apply] using hx),
        c.apply_symm_apply x⟩

/-- The normalizer of the given compact Cartan is the subgroup of the
original group whose actual complex adjoint maps carry it onto itself.

Blueprint: unitary_shimura.actual_compact_cartan_normalizer
-/
def compactCartanNormalizer (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) :
    Subgroup K where
  carrier := {g | a.map (complexificationLieEquiv
    (LieGroups.lieAdjointEquiv (I := I) g)).toLieHom = a}
  one_mem' := (map_eq_iff_mem_of_lieEquiv a _).mpr fun x ↦ by
    rw [adjoint_complex_one]
  mul_mem' := by
    intro g h hg hh
    apply (map_eq_iff_mem_of_lieEquiv a _).mpr
    intro x
    rw [adjoint_complex_mul, (map_eq_iff_mem_of_lieEquiv a _).mp hg,
      (map_eq_iff_mem_of_lieEquiv a _).mp hh]
  inv_mem' := by
    intro g hg
    apply (map_eq_iff_mem_of_lieEquiv a _).mpr
    intro x
    have h := (map_eq_iff_mem_of_lieEquiv a _).mp hg
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g⁻¹) x)
    rw [← adjoint_complex_mul, mul_inv_cancel, adjoint_complex_one] at h
    exact h.symm

/-- Membership supplies preservation by the same actual adjoint map.

Blueprint: unitary_shimura.actual_compact_cartan_normalizer
-/
theorem compactCartanNormalizer_preserves
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K))
    (g : compactCartanNormalizer (I := I) a) :
    a.map (complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (g : K))).toLieHom = a := g.property

end Langlands.RealCoveringGroups
