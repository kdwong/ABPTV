import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactOccurrenceBijection
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaOrthogonalRestriction

/-! # The algebraic form of Theorem 1.5

The Lie algebras are given with their real forms. Compact types and
unitarity are evaluated on restriction of the rational group action.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable (KM KO KSO LO : ℕ → Type*)
  [∀ n, Group (KM n)] [∀ n, Group (KO n)] [∀ n, Group (KSO n)]
  [∀ n, LieRing (LO n)] [∀ n, LieAlgebra ℝ (LO n)]
  (detHalf : ∀ n, FDRep ℂ (KM n)) (iSO : ∀ n, KSO n →* KO n)

variable (LM : ℕ → Type*) [∀ n, LieRing (LM n)] [∀ n, LieAlgebra ℝ (LM n)]

local notation "U" => JointRepresentation.IsUnitarizableClass

variable
  (JM : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KM n) (ℂ ⊗[ℝ] LM n) ↦ True))
  (JO : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n) ↦ True))
  (thetaLift : ∀ l N, JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KM l) (ℂ ⊗[ℝ] LM l) ↦ True) →
    JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KO N) (ℂ ⊗[ℝ] LO N) ↦ True) → Prop)

variable
  (h14_1 : ∀ n ν σ, thetaLift n n (JM n ν) σ ↔ σ = JO n ν)
  (h14_2 : ∀ n ν, U (JO n ν) ↔ U (JM n ν))
  (hRestriction : ∀ n ν (θπ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n)),
    Quotient.mk _ ⟨θπ, True.intro⟩ = JO n ν →
    (U (JO n ν) ↔ IsUnitarizable (θπ.compactAction.comp (iSO n)) (realLieAction θπ.lieAction)))

include h14_1 h14_2 hRestriction in
/-- Theorem 1.5 for algebraic Harish-Chandra modules. The compact subgroup
of the metaplectic cover acts through r. The half-determinant type and the
invariant positive Hermitian form refer to this compact subgroup.

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
theorem theorem15 (K : ℕ → Type*) [∀ n, Group (K n)]
    (P : ∀ n, HarishChandraPair (K n) (ℂ ⊗[ℝ] LM n)) (r : ∀ n, KM n →* K n)
    (hParametrization : ∀ n, 0 < n →
      ∀ π : JointRepresentation.{0} (K n) (ℂ ⊗[ℝ] LM n),
        IsHarishChandraModule (P n) π.compactAction π.lieAction →
        IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V →
        (π.restrictGroup (r n)).ContainsCompactType (detHalf n) →
        ∃ ν, Quotient.mk _ ⟨π.restrictGroup (r n), True.intro⟩ = JM n ν)
    (n : ℕ) (hn : 0 < n) (π : JointRepresentation.{0} (K n) (ℂ ⊗[ℝ] LM n))
    (hHC : IsHarishChandraModule (P n) π.compactAction π.lieAction)
    (hirr : IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V)
    (hdet : (π.restrictGroup (r n)).ContainsCompactType (detHalf n))
    (θπ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n))
    (hθ : thetaLift n n
      (Quotient.mk _ ⟨π.restrictGroup (r n), True.intro⟩)
      (Quotient.mk _ ⟨θπ, True.intro⟩)) :
    (π.restrictGroup (r n)).IsUnitarizable ↔
      IsUnitarizable (θπ.compactAction.comp (iSO n)) (realLieAction θπ.lieAction) := by
  obtain ⟨ν, hπ⟩ := hParametrization n hn π hHC hirr hdet
  have hθπ := (h14_1 n ν (Quotient.mk _ ⟨θπ, True.intro⟩)).mp (hπ ▸ hθ)
  calc
    (π.restrictGroup (r n)).IsUnitarizable ↔ U (JM n ν) := by
      change U (Quotient.mk _ ⟨π.restrictGroup (r n), True.intro⟩) ↔ _
      rw [hπ]
    _ ↔ U (JO n ν) := (h14_2 n ν).symm
    _ ↔ _ := hRestriction n ν θπ hθπ

end Langlands.RealCoveringGroups
