import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactOccurrenceBijection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaMetaplecticUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaOrthogonalRestriction

/-! # Theorem 1.5 -/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance theorem15RealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance theorem15ScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable (KM KO KSO LO : ℕ → Type*)
  [∀ n, Group (KM n)] [∀ n, Group (KO n)] [∀ n, Group (KSO n)]
  [∀ n, LieRing (LO n)] [∀ n, LieAlgebra ℝ (LO n)]
  (detHalf : ∀ n, FDRep ℂ (KM n)) (iSO : ∀ n, KSO n →* KO n)

variable {EM HM EKM HKM GM : ℕ → Type*}
  [∀ n, NormedAddCommGroup (EM n)] [∀ n, NormedSpace ℝ (EM n)]
  [∀ n, CompleteSpace (EM n)] [∀ n, FiniteDimensional ℝ (EM n)]
  [∀ n, TopologicalSpace (HM n)] [∀ n, Group (GM n)] [∀ n, TopologicalSpace (GM n)]
  [∀ n, ChartedSpace (HM n) (GM n)] [∀ n, T2Space (GM n)]
  (IM : ∀ n, ModelWithCorners ℝ (EM n) (HM n)) [∀ n, LieGroup (IM n) ∞ (GM n)]
  [∀ n, NormedAddCommGroup (EKM n)] [∀ n, NormedSpace ℝ (EKM n)]
  [∀ n, CompleteSpace (EKM n)] [∀ n, FiniteDimensional ℝ (EKM n)]
  [∀ n, TopologicalSpace (HKM n)] [∀ n, TopologicalSpace (KM n)]
  [∀ n, ChartedSpace (HKM n) (KM n)] [∀ n, T2Space (KM n)] [∀ n, CompactSpace (KM n)]
  (IKM : ∀ n, ModelWithCorners ℝ (EKM n) (HKM n)) [∀ n, LieGroup (IKM n) ∞ (KM n)]
  (iM : ∀ n, KM n →* GM n)

local instance theorem15MetaplecticLieGroup (n : ℕ) :
    LieGroup (IM n) (minSmoothness ℝ 3) (GM n) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "U" => JointRepresentation.IsUnitarizableClass

variable
  (JM : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KM n) (ℂ ⊗[ℝ] GroupLieAlgebra (IM n) (GM n)) ↦ True))
  (JO : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n) ↦ True))
  (thetaLift : ∀ l N, JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KM l) (ℂ ⊗[ℝ] GroupLieAlgebra (IM l) (GM l)) ↦ True) →
    JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KO N) (ℂ ⊗[ℝ] LO N) ↦ True) → Prop)

variable
  (hParametrization : ∀ (n : ℕ), 0 < n →
    ∀ (π : JointRepresentation.{0} (KM n) (ℂ ⊗[ℝ] GroupLieAlgebra (IM n) (GM n))),
      IsHarishChandraModule (IG := IM n) (IK := IKM n) (iM n) π.compactAction π.lieAction →
      IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V →
      π.ContainsCompactType (detHalf n) →
      ∃ ν, Quotient.mk _ ⟨π, True.intro⟩ = JM n ν)
  (h14_1 : ∀ n ν σ, thetaLift n n (JM n ν) σ ↔ σ = JO n ν)
  (h14_2 : ∀ n ν, U (JO n ν) ↔ U (JM n ν))
  (hRestriction : ∀ n ν (θπ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n)),
    Quotient.mk _ ⟨θπ, True.intro⟩ = JO n ν →
    (U (JO n ν) ↔ IsUnitarizable (θπ.compactAction.comp (iSO n)) (realLieAction θπ.lieAction)))

include hParametrization h14_1 h14_2 hRestriction in
/-- The Howe equivalence for an irreducible Harish-Chandra module containing
the half-determinant compact type. The deductions from Section 5, Lemma
14.1, Theorem 14.2 and the orthogonal restriction comparison enter through
their conclusions.

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
theorem theorem15 (n : ℕ) (hn : 0 < n)
    (π : JointRepresentation.{0} (KM n)
      (ℂ ⊗[ℝ] GroupLieAlgebra (IM n) (GM n)))
    (hHC : IsHarishChandraModule (IG := IM n) (IK := IKM n) (iM n)
      π.compactAction π.lieAction)
    (hirr : IsSimpleModule (jointActionAlgebra π.compactAction π.lieAction) π.V)
    (hdet : π.ContainsCompactType (detHalf n))
    (θπ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n))
    (hθ : thetaLift n n
      (Quotient.mk _ ⟨π, True.intro⟩)
      (Quotient.mk _ ⟨θπ, True.intro⟩)) :
    π.IsUnitarizable ↔
      IsUnitarizable (θπ.compactAction.comp (iSO n)) (realLieAction θπ.lieAction) := by
  obtain ⟨ν, hπ⟩ := hParametrization n hn π hHC hirr hdet
  have hθπ := (h14_1 n ν (Quotient.mk _ ⟨θπ, True.intro⟩)).mp (hπ ▸ hθ)
  calc
    π.IsUnitarizable ↔ U (JM n ν) := by
      change U (Quotient.mk _ ⟨π, True.intro⟩) ↔ _
      rw [hπ]
    _ ↔ U (JO n ν) := (h14_2 n ν).symm
    _ ↔ _ := hRestriction n ν θπ hθπ

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.theorem15
