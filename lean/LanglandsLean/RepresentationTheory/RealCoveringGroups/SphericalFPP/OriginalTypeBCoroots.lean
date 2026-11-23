import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootWeights

/-! # Simple-coroot pairings in the project's original odd orthogonal coordinates

The existing original matrix-Cartan comparison supplies the root-set
certificate used in Lemma 14.6. The pairings are then evaluated in the
original split coordinates themselves. This is part of the final review.
-/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan LieRing.ofAssociativeRing

/-- The coefficient of a functional in the coordinate dual basis is its value
on the corresponding coordinate vector. -/
theorem dual_basis_coefficient_in_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (x : V ≃ₗ[ℝ] (Fin n → ℝ)) (e : Basis (Fin n) ℝ (Dual ℝ V))
    (he : ∀ i H, e i H = x H i) (q : Dual ℝ V) (i : Fin n) :
    e.equivFun q i = q (x.symm (Pi.single i 1)) := by
  have h := congrArg (fun v : Dual ℝ V ↦ v (x.symm (Pi.single i 1))) (e.sum_repr q)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at h
  simpa [LinearMap.sum_apply, he, Basis.equivFun_apply, Pi.single_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- The project's original paired odd-orthogonal Cartan coordinates
have adjacent-difference and twice-final-coordinate simple coroot
pairings. The coordinate root-set assertion is supplied by the existing
original matrix comparison, rather than assumed independently.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem exists_original_typeB_simple_coroot_pairings
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeB (Fin (r + 1)) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin (r + 1) → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeB (Fin (r + 1)) ℝ) := typeBDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H)))) →
      ∃ (b : (IsKilling.rootSystem a).Base) (s : b.support ≃ Fin (r + 1)),
        (∀ (q : Dual ℝ a) (i : Fin r),
          q (IsKilling.coroot (s.symm i.castSucc).val.val) =
            q (x.symm (Pi.single i.castSucc 1)) - q (x.symm (Pi.single i.succ 1))) ∧
        ∀ q : Dual ℝ a, q (IsKilling.coroot (s.symm (Fin.last r)).val.val) =
          2 * q (x.symm (Pi.single (Fin.last r) 1)) := by
  classical
  intro a₀ u hu
  obtain ⟨e, he, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  obtain ⟨b, s, _, _, hchain, hlast⟩ :=
    exists_typeB_simple_coroot_pairings (IsKilling.rootSystem a) e hroots
  have hcoords := dual_basis_coefficient_in_coordinates x e he
  refine ⟨b, s, ?_, ?_⟩
  · intro q i
    have h := hchain q i
    change q (IsKilling.coroot (s.symm i.castSucc).val.val) =
      e.equivFun q i.castSucc - e.equivFun q i.succ at h
    rwa [hcoords, hcoords] at h
  · intro q
    have h := hlast q
    change q (IsKilling.coroot (s.symm (Fin.last r)).val.val) =
      2 * e.equivFun q (Fin.last r) at h
    rwa [hcoords] at h

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_original_typeB_simple_coroot_pairings
#print axioms Langlands.RealCoveringGroups.exists_rootSetB_of_typeB_pairedRootWeights
