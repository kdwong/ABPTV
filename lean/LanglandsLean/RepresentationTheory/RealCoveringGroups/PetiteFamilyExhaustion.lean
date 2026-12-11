import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactUnitarityDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalMultiplicityDualInvariants

/-!
# Nonnegativity on an exhaustive compact family

Home entry: `unitary_shimura.spherical_petite_compact_exhaustion`.
Compact isomorphisms identify the corresponding isotypic subspaces.
Adjoining the trivial compact type does not change nonnegativity of a
spherically normalized invariant form.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

/-- A trivial compact Cartan constituent gives a nonzero spherical
multiplicity space. The compact Cartan is finite. -/
theorem compactMultiplicity_nontrivial_of_trivial_occurrence
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (A K : Subgroup G) [Finite ↥(A ⊓ K)] (ρ : Representation ℂ K V)
    (j : IntertwiningMap (Representation.trivial ℂ ↥(A ⊓ K) ℂ)
      (ρ.comp (Subgroup.inclusion inf_le_right))) (hj : Function.Injective j) :
    Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ) := by
  letI : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  exact nontrivial_trivial_intertwiningMap_of_fixed
    (ρ.comp (Subgroup.inclusion inf_le_right)) (j 1)
    (fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm)))
    (fun g ↦ (j.isIntertwining _ _ g 1).symm)

/-- A nonzero spherical multiplicity for a finite Cartan gives a nonzero fixed vector. -/
theorem exists_ne_zero_fixed_of_nontrivial_compactMultiplicity
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (A K : Subgroup G) [Finite ↥(A ⊓ K)] (ρ : Representation ℂ K V)
    (h : Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ)) :
    ∃ v : V, v ≠ 0 ∧ v ∈ Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K))) := by
  letI := h
  letI : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := exists_ne
    (0 : CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ)
  obtain ⟨j, hj⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) _ f hf
  exact ⟨j 1, fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm)),
    fun g ↦ (j.isIntertwining _ _ g 1).symm⟩

/-- A level bound holds on every generator represented, up to sign,
in the family on which that bound is imposed. -/
theorem representationLevel_bound_of_generator_sign
    {E H K V η : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (Z : η → GroupLieAlgebra I K) (c : ℝ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ Z c)
    (X : GroupLieAlgebra I K) (hX : ∃ a, Z a = X ∨ Z a = -X)
    (z : ℂ) (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ X).HasEigenvalue z) :
    ‖z‖ ≤ c := by
  obtain ⟨a, ha | ha⟩ := hX
  · exact hl.2 a z (ha.symm ▸ hz)
  · have he : (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z a)).HasEigenvalue
        (-z) := by
      rw [ha, imaginaryFiniteRepresentationDifferential_neg]
      exact Module.End.hasEigenvalue_neg_iff.mpr (by simpa only [neg_neg] using hz)
    simpa only [norm_neg] using hl.2 a (-z) he

/-- Isomorphic compact representations have the same isotypic subspace
in every ambient representation. -/
theorem iSup_intertwining_range_eq_of_equiv
    {K U V W : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ K U} {υ : Representation ℂ K V}
    (ρ : Representation ℂ K W) (e : Representation.Equiv τ υ) :
    (⨆ j : IntertwiningMap τ ρ, j.toLinearMap.range) =
      ⨆ j : IntertwiningMap υ ρ, j.toLinearMap.range := by
  apply le_antisymm
  · apply iSup_le
    intro j x hx
    obtain ⟨v, hv⟩ := hx
    apply Submodule.mem_iSup_of_mem (j.comp e.symm.toIntertwiningMap)
    exact ⟨e v, (congrArg j (e.symm_apply_apply v)).trans hv⟩
  · apply iSup_le
    intro j x hx
    obtain ⟨v, hv⟩ := hx
    apply Submodule.mem_iSup_of_mem (j.comp e.toIntertwiningMap)
    exact ⟨e.symm v, (congrArg j (e.apply_symm_apply v)).trans hv⟩

/-- Positivity on the spherical line implies nonnegativity on the
trivial isotypic subspace.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem normalized_form_nonnegative_on_trivial_isotypic
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ K V)
    (hsph : Module.finrank ℂ π.invariants = 1)
    (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hpos : 0 < (B (v : V) (v : V)).re) :
    ∀ x ∈ (⨆ j : IntertwiningMap (Representation.trivial ℂ K ℂ) π,
      j.toLinearMap.range), 0 ≤ (B x x).re := by
  have hle : (⨆ j : IntertwiningMap (Representation.trivial ℂ K ℂ) π,
      j.toLinearMap.range) ≤ π.invariants := by
    apply iSup_le
    intro j x hx
    obtain ⟨a, rfl⟩ := hx
    rw [Representation.mem_invariants]
    intro k
    have hj := j.isIntertwining _ _ k a
    change j a = π k (j a) at hj
    exact hj.symm
  intro x hx
  let w : π.invariants := ⟨x, hle hx⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hsph w
  have haV : a • (v : V) = x := congrArg Subtype.val ha
  rw [← haV]
  have hB : B (a • (v : V)) (a • (v : V)) =
      (Complex.normSq a : ℂ) * B (v : V) (v : V) := by
    simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
      starRingEnd_apply, smul_eq_mul]
    rw [← mul_assoc, Complex.normSq_eq_conj_mul_self, mul_comm a (star a)]
    simp only [starRingEnd_apply]
  rw [hB]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using mul_nonneg (Complex.normSq_nonneg a) hpos.le

/-- The trivial type may be omitted from any testing family when the
form is normalized to be positive on the spherical line.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem nonnegative_family_iff_away_from_trivial
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (F : Set (FDRep ℂ K)) (π : Representation ℂ K V)
    (hsph : Module.finrank ℂ π.invariants = 1) (v : π.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hpos : 0 < (B (v : V) (v : V)).re) :
    IsNonnegativeOnCompactFamily F π B ↔ IsNonnegativeOnCompactFamily
      {τ | τ ∈ F ∧ ¬Nonempty (Representation.Equiv τ.ρ
        (Representation.trivial ℂ K ℂ))} π B := by
  classical
  constructor
  · intro h τ hτ
    exact h τ hτ.1
  · intro h τ hτ x hx
    by_cases ht : Nonempty (Representation.Equiv τ.ρ (Representation.trivial ℂ K ℂ))
    · obtain ⟨e⟩ := ht
      rw [iSup_intertwining_range_eq_of_equiv π e] at hx
      exact normalized_form_nonnegative_on_trivial_isotypic π hsph v hv B hpos x hx
    · exact h τ ⟨hτ, ht⟩ x hx

/-- Detection on the full petite family implies detection on a family
which exhausts it up to compact isomorphism and the trivial type.

Blueprint: unitary_shimura.spherical_petite_compact_exhaustion
-/
theorem spherical_unitarizable_iff_of_petite_exhaustion
    {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (P C : Set (FDRep ℂ K)) (π : Representation ℂ K V)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (h13_23 : IsUnitarizable π σ ↔ IsNonnegativeOnCompactFamily P π b)
    (hC : C ⊆ P)
    (hexhaust : ∀ τ ∈ P,
      Nonempty (Representation.Equiv τ.ρ (Representation.trivial ℂ K ℂ)) ∨
        ∃ υ ∈ C, Nonempty (Representation.Equiv τ.ρ υ.ρ))
    (h0 : ∀ v ∈ (⨆ j : IntertwiningMap (Representation.trivial ℂ K ℂ) π,
      j.toLinearMap.range), 0 ≤ (b v v).re) :
    IsUnitarizable π σ ↔ IsNonnegativeOnCompactFamily C π b := by
  constructor
  · intro h
    exact (h13_23.mp h).mono hC
  · intro h
    apply h13_23.mpr
    intro τ hτ v hv
    rcases hexhaust τ hτ with htrivial | hfamily
    · obtain ⟨e⟩ := htrivial
      rw [iSup_intertwining_range_eq_of_equiv π e] at hv
      exact h0 v hv
    · obtain ⟨υ, hυ, ⟨e⟩⟩ := hfamily
      rw [iSup_intertwining_range_eq_of_equiv π e] at hv
      exact h υ hυ v hv

end Langlands.RealCoveringGroups
