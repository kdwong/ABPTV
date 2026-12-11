import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRotationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! # Intertwiners and highest weights of smooth compact representations -/

noncomputable section

open CategoryTheory LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- Intertwining the quarters of generating periodic genuine petite rotations
implies intertwining the two actions of the whole compact group.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem intertwines_of_genuine_petite_quarter_rotations
    {J : Type*} (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (rot : J → ℝ → K)
    (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (rot j)) (h0 : ∀ j, rot j 0 = 1)
    (hmul : ∀ j s t, rot j (s + t) = rot j s * rot j t)
    (hperiod : ∀ j, rot j (4 * Real.pi) = 1)
    (hρg : ∀ j, ρ (rot j (2 * Real.pi)) = -1)
    (hσg : ∀ j, σ (rot j (2 * Real.pi)) = -1)
    (hρlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (rot j) (h0 j))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hσlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential hW σ hσ
      (rootCompactGenerator (I := I) (rot j) (h0 j))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (F : V →ₗ[ℂ] W) (hends : ∀ j v, F (ρ (rot j (Real.pi / 2)) v) = σ (rot j (Real.pi / 2)) (F v)) :
    ∀ g v, F (ρ g v) = σ g (F v) := by
  apply intertwines_of_periodic_rotation_differentials hV hW ρ σ hρ hσ rot hs h0 hmul hperiod hgen F
  intro j v
  have hneg : rot j (-(Real.pi / 2)) = (rot j (Real.pi / 2))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← hmul, neg_add_cancel, h0]
  have hneg' := (linearIntertwiningSubgroup ρ σ F).inv_mem (hends j)
  rw [← hneg] at hneg'
  change ∀ w, F (ρ (rot j (-(Real.pi / 2))) w) =
    σ (rot j (-(Real.pi / 2))) (F w) at hneg'
  have hπ : rot j Real.pi = rot j (Real.pi / 2) * rot j (Real.pi / 2) := by
    rw [← hmul, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  have hhalf (v : V) : F (ρ (rot j Real.pi) v) = σ (rot j Real.pi) (F v) := by
    rw [hπ]; simp only [map_mul, Module.End.mul_apply, hends]
  rw [genuine_petite_rotation_differential hV ρ hρ _ (hs j) (h0 j) (hmul j)
      (hperiod j) (hρg j) (hρlevel j),
    genuine_petite_rotation_differential hW σ hσ _ (hs j) (h0 j) (hmul j)
      (hperiod j) (hσg j) (hσlevel j)]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, hends, hneg', hhalf]

-- Deliberately unmarked: the compact highest-weight predicates specialize
-- these same joint eigenvector and annihilation conditions.
/-- Existence of a nonzero joint diagonal eigenvector annihilated by the
specified positive directions of the complexified group Lie algebra. -/
def HasDifferentialHighestWeight {A B : Type*} (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (X : A → ℂ ⊗[ℝ] GroupLieAlgebra I K) (Y : B → B → ℂ ⊗[ℝ] GroupLieAlgebra I K)
    (P : B → B → Prop) (weight : A → ℂ) : Prop :=
  ∃ v : V, v ≠ 0 ∧
    (∀ i, complexifiedFiniteRepresentationDifferential hV ρ hρ (X i) v = weight i • v) ∧
    ∀ i j, P i j → complexifiedFiniteRepresentationDifferential hV ρ hρ (Y i j) v = 0

/-- Equivalences of smooth representations preserve the specified highest weight. -/
theorem HasDifferentialHighestWeight.of_equiv
    {A B : Type*} {hV : Module.Finite ℂ V} {ρ : Representation ℂ K V}
    {hρ : IsSmoothFiniteRepresentation (I := I) hV ρ}
    {X : A → ℂ ⊗[ℝ] GroupLieAlgebra I K} {Y : B → B → ℂ ⊗[ℝ] GroupLieAlgebra I K}
    {P : B → B → Prop} {weight : A → ℂ}
    (H : HasDifferentialHighestWeight hV ρ hρ X Y P weight)
    (hW : Module.Finite ℂ W) (σ : Representation ℂ K W)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ) (e : Representation.Equiv ρ σ) :
    HasDifferentialHighestWeight hW σ hσ X Y P weight := by
  obtain ⟨v, hv, hd, hp⟩ := H
  have hn (Z : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
      e (complexifiedFiniteRepresentationDifferential hV ρ hρ Z v) =
        complexifiedFiniteRepresentationDifferential hW σ hσ Z (e v) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hW hV σ ρ hσ hρ
      e.toLinearEquiv.toLinearMap (e.toIntertwiningMap.isIntertwining ρ σ) Z v
  refine ⟨e v, e.toLinearEquiv.map_ne_zero_iff.mpr hv, ?_, ?_⟩
  · intro i; rw [← hn, hd, map_smul]
  · intro i j hij; rw [← hn, hp i j hij, map_zero]

end Langlands.RealCoveringGroups
