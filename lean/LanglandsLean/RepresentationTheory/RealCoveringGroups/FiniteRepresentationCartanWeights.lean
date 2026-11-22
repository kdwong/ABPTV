import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weights of the actual differentiated Cartan action

Home node: unitary_shimura.finite_representation_cartan_weights.
The action on the original space is the pullback of the existing
endomorphism evaluation action along the actual differentiated
representation and the original Lie subalgebra inclusion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

section LieModule

variable {L W : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing.IsNilpotent L]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [FiniteDimensional ℂ W]

private theorem exists_weight_of_hasEigenvalue_toEnd (X : L) (a : ℂ)
    (ha : (LieModule.toEnd ℂ L W X).HasEigenvalue a) :
    ∃ χ : LieModule.Weight ℂ L W, χ X = a := by
  by_contra! hn
  let N := LieModule.genWeightSpaceOf W a X
  have hN : N ≠ ⊥ := by
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    have hvN : v ∈ N := by
      apply (LieModule.mem_genWeightSpaceOf W a X v).mpr
      refine ⟨1, ?_⟩
      change LieModule.toEnd ℂ L W X v - a • v = 0
      exact sub_eq_zero.mpr hv.apply_eq_smul
    intro he
    exact hv.2 (by simpa only [he, LieSubmodule.mem_bot] using hvN)
  apply hN
  rw [LieModule.eq_iSup_inf_genWeightSpace ℂ L W N]
  apply iSup_eq_bot.mpr
  intro χ
  exact disjoint_iff.mp
    ((LieModule.disjoint_genWeightSpaceOf ℂ L W (Ne.symm (hn χ))).mono_right
      (LieModule.genWeightSpace_le_genWeightSpaceOf W X (χ : L → ℂ)))

private theorem hasEigenvalue_toEnd_iff_exists_weightSpace (X : L) (a : ℂ) :
    (LieModule.toEnd ℂ L W X).HasEigenvalue a ↔
      ∃ ξ : Module.Dual ℂ L, LieModule.weightSpace W (ξ : L → ℂ) ≠ ⊥ ∧ ξ X = a := by
  constructor
  · intro ha
    obtain ⟨χ, hχ⟩ := exists_weight_of_hasEigenvalue_toEnd X a ha
    obtain ⟨v, hv, hact⟩ := LieModule.exists_forall_lie_eq_smul ℂ L W χ
    refine ⟨χ.toLinear, ?_, hχ⟩
    intro he
    change LieModule.weightSpace W (χ : L → ℂ) = ⊥ at he
    have hm : v ∈ LieModule.weightSpace W (χ : L → ℂ) :=
      (LieModule.mem_weightSpace (M := W) (χ : L → ℂ) v).mpr hact
    exact hv (by simpa only [he, LieSubmodule.mem_bot] using hm)
  · rintro ⟨ξ, hξ, he⟩
    have hg : LieModule.genWeightSpace W (ξ : L → ℂ) ≠ ⊥ :=
      ne_bot_of_le_ne_bot hξ (LieModule.weightSpace_le_genWeightSpace W (ξ : L → ℂ))
    let χ : LieModule.Weight ℂ L W := ⟨ξ, hg⟩
    rw [← he]
    exact χ.hasEigenvalueAt X

private theorem finite_ordinary_weights :
    {ξ : Module.Dual ℂ L | LieModule.weightSpace W (ξ : L → ℂ) ≠ ⊥}.Finite := by
  let f : LieModule.Weight ℂ L W → Module.Dual ℂ L := fun χ ↦ χ.toLinear
  apply (Set.finite_range f).subset
  intro ξ hξ
  have hg : LieModule.genWeightSpace W (ξ : L → ℂ) ≠ ⊥ :=
    ne_bot_of_le_ne_bot hξ (LieModule.weightSpace_le_genWeightSpace W (ξ : L → ℂ))
  refine ⟨⟨ξ, hg⟩, ?_⟩
  ext X
  rfl

end LieModule

attribute [local instance] LieRing.ofAssociativeRing

private local instance finiteCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

private local instance finiteCartanCompleteSpace : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Eigenvalues of the actual differentiated action on a nilpotent complex
Lie subalgebra are exactly the evaluations of its ordinary weights.

Blueprint: unitary_shimura.finite_representation_cartan_weights
-/
theorem hasEigenvalue_complexifiedFiniteRepresentationDifferential_iff_exists_weight
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) [LieRing.IsNilpotent a]
    (X : a) (z : ℂ) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    (complexifiedFiniteRepresentationDifferential hV ρ hρ (X : _)).HasEigenvalue z ↔
      ∃ ξ : Module.Dual ℂ a, LieModule.weightSpace V (ξ : a → ℂ) ≠ ⊥ ∧ ξ X = z := by
  intro d
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  let := hV
  change (LieModule.toEnd ℂ a V X).HasEigenvalue z ↔ _
  exact hasEigenvalue_toEnd_iff_exists_weightSpace X z

/-- The ordinary weights of the actual differentiated Cartan restriction
form a finite set in the dual of the original Lie subalgebra.

Blueprint: unitary_shimura.finite_representation_cartan_weights
-/
theorem finite_weightSpace_complexifiedFiniteRepresentation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) [LieRing.IsNilpotent a] :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    {ξ : Module.Dual ℂ a | LieModule.weightSpace V (ξ : a → ℂ) ≠ ⊥}.Finite := by
  intro d
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  let := hV
  exact finite_ordinary_weights

/-- Both actual adjoint comparisons give the spectral-level criterion in
terms of the ordinary weights of the actual Cartan restriction.

Blueprint: unitary_shimura.finite_representation_cartan_weights
-/
theorem hasRepresentationLevelAtMost_iff_weight_bounds_of_adjoint_comparisons
    {J : Type*} (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) [LieRing.IsNilpotent a]
    (Z : J → GroupLieAlgebra I K) (D : Set a)
    (hforward : ∀ j, ∃ X ∈ D, ∃ g : K,
      (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (Complex.I ⊗ₜ[ℝ] Z j) ∨
      (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
        -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (Complex.I ⊗ₜ[ℝ] Z j))
    (hconverse : ∀ X ∈ D, ∃ j, ∃ g : K,
      (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (Complex.I ⊗ₜ[ℝ] Z j) ∨
      (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
        -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (Complex.I ⊗ₜ[ℝ] Z j))
    (c : ℝ) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    HasRepresentationLevelAtMost hV ρ hρ Z c ↔
      0 ≤ c ∧ ∀ X ∈ D, ∀ ξ : Module.Dual ℂ a,
        LieModule.weightSpace V (ξ : a → ℂ) ≠ ⊥ → ‖ξ X‖ ≤ c := by
  intro d
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  have hspec (X : a) (b : ℂ) :=
    hasEigenvalue_complexifiedFiniteRepresentationDifferential_iff_exists_weight hV ρ hρ a X b
  have hc := hasRepresentationLevelAtMost_iff_of_adjoint_comparisons hV ρ hρ Z
    ((fun X : a ↦ (X : ℂ ⊗[ℝ] GroupLieAlgebra I K)) '' D)
    (by
      intro j
      obtain ⟨X, hX, g, hg⟩ := hforward j
      exact ⟨X, ⟨X, hX, rfl⟩, g, hg⟩)
    (by
      rintro _ ⟨X, hX, rfl⟩
      exact hconverse X hX) c
  refine hc.trans ?_
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun X hX ξ hξ ↦ ?_⟩
    exact h X ⟨X, hX, rfl⟩ (ξ X) ((hspec X (ξ X)).mpr ⟨ξ, hξ, rfl⟩)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    rintro _ ⟨X, hX, rfl⟩ b hb
    obtain ⟨ξ, hξ, he⟩ := (hspec X b).mp hb
    rw [← he]
    exact h X hX ξ hξ

/-- Every ordinary weight has half-integral value on a direction compared
up to sign with a normalized rotation of actual period four pi.

Blueprint: unitary_shimura.finite_representation_cartan_weights
-/
theorem weight_eq_int_div_two_of_adjoint_comparison
    {J : Type*} (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (a : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K)) [LieRing.IsNilpotent a]
    (γ : J → ℝ → K) (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j))
    (h0 : ∀ j, γ j 0 = 1) (hmul : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hperiod : ∀ j, γ j (4 * Real.pi) = 1)
    (D : Set a)
    (hconverse : ∀ X ∈ D, ∃ j, ∃ g : K,
      (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j)) ∨
      (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) =
        -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
          (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j))) :
    let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp a.incl
    letI : LieRingModule a V := LieRingModule.compLieHom V d
    letI : LieModule ℂ a V := LieModule.compLieHom V d
    ∀ X ∈ D, ∀ ξ : Module.Dual ℂ a,
      LieModule.weightSpace V (ξ : a → ℂ) ≠ ⊥ →
        ∃ n : ℤ, ξ X = (n : ℂ) / 2 := by
  intro d
  let : LieRingModule a V := LieRingModule.compLieHom V d
  let : LieModule ℂ a V := LieModule.compLieHom V d
  intro X hX ξ hξ
  have he := (hasEigenvalue_complexifiedFiniteRepresentationDifferential_iff_exists_weight
    hV ρ hρ a X (ξ X)).mpr ⟨ξ, hξ, rfl⟩
  obtain ⟨j, g, hg⟩ := hconverse X hX
  rcases hg with hg | hg
  · rw [hg] at he
    have hz := (hasEigenvalue_complexifiedFiniteRepresentationDifferential_lieAdjoint_iff
      hV ρ hρ g (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j)) (ξ X)).mp he
    exact four_pi_period_imaginary_eigenvalue hV ρ hρ (γ j) (hs j) (h0 j)
      (hmul j) (hperiod j) (ξ X) hz
  · rw [hg, map_neg, Module.End.hasEigenvalue_neg_iff] at he
    have hz := (hasEigenvalue_complexifiedFiniteRepresentationDifferential_lieAdjoint_iff
      hV ρ hρ g (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ j) (h0 j)) (-(ξ X))).mp he
    obtain ⟨n, hn⟩ := four_pi_period_imaginary_eigenvalue hV ρ hρ (γ j) (hs j) (h0 j)
      (hmul j) (hperiod j) (-(ξ X)) hz
    refine ⟨-n, ?_⟩
    simpa only [Int.cast_neg, neg_div] using (neg_eq_iff_eq_neg.mp hn)

end Langlands.RealCoveringGroups
