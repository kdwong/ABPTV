import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialLocal
import LieGroups.ConnectedGeneration
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Irreducibility of the original differentiated representation

Home node: unitary_shimura.finite_representation_irreducibility.
The finite-basis realization is used only to prove exponential invariance.
The final Lie module is the original space with the original complexified
orbit differential, with no separately supplied infinitesimal action.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped Manifold ContDiff TensorProduct Pointwise

namespace Langlands.RealCoveringGroups

section Exponential

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

local instance finiteIrreducibilityCompleteSpace : CompleteSpace F :=
  FiniteDimensional.complete ℂ F

private theorem exp_preserves_submodule (P : Submodule ℂ F) (D : F →L[ℂ] F)
    (hD : ∀ w ∈ P, D w ∈ P) (w : F) (hw : w ∈ P) :
    NormedSpace.exp D w ∈ P := by
  have hp (n : ℕ) : ∀ z ∈ P, (D ^ n) z ∈ P := by
    induction n with
    | zero => intro z hz; simpa only [pow_zero, one_apply_eq_self] using hz
    | succ n ih =>
      intro z hz
      rw [pow_succ']
      exact hD _ (ih z hz)
  let eval : (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F w
  rw [NormedSpace.exp_eq_tsum ℂ]
  change eval (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • D ^ n) ∈ P
  rw [eval.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D)]
  exact tsum_mem P.closed_of_finiteDimensional fun n ↦
    P.smul_mem _ (hp n w hw)

end Exponential

attribute [local instance] LieRing.ofAssociativeRing

local instance finiteIrreducibilityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance finiteIrreducibilitySourceComplete : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

/-- In a connected Lie group representation, invariance under the actual
orbit differential implies invariance under the original group action.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem submodule_invariant_of_finiteRepresentationDifferential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (N : Submodule ℂ V)
    (hN : ∀ X : GroupLieAlgebra I K, ∀ v ∈ N,
      finiteRepresentationDifferential hV ρ hρ X v ∈ N) :
    ∀ g : K, ∀ v ∈ N, ρ g v ∈ N := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨R, hR, hact, hdiff⟩ :=
    exists_smooth_units_realizing_finiteRepresentationDifferential hV ρ hρ
  let P := N.map e.toLinearMap
  let D (X : GroupLieAlgebra I K) : F →L[ℂ] F :=
    LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieDifferential R X)
  have hD (X : GroupLieAlgebra I K) : ∀ w ∈ P, D X w ∈ P := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨finiteRepresentationDifferential hV ρ hρ X v, hN X v hv, ?_⟩
    exact hdiff X v
  have hExp (X : GroupLieAlgebra I K) :
      (R (LieGroups.lieExp X) : F →L[ℂ] F) = NormedSpace.exp (D X) := by
    rw [LieGroups.lieExp_map R hR, ← lieGroupExp_eq_lieExp, units_val_lieGroupExp]
  have hInvExp (X : GroupLieAlgebra I K) (v : V) (hv : v ∈ N) :
      ρ (LieGroups.lieExp X) v ∈ N := by
    have he : e (ρ (LieGroups.lieExp X) v) ∈ P := by
      rw [hact, hExp]
      exact exp_preserves_submodule P (D X) (hD X) (e v) ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := he
    exact e.injective he ▸ hw
  let A : K →* (V ≃ₗ[ℂ] V) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp ρ.asGroupHom
  let S : Subgroup K := (MulAction.stabilizer (V ≃ₗ[ℂ] V) N).comap A
  have hS : S = ⊤ := by
    apply LieGroups.subgroup_eq_top_of_lieExp_mem (I := I)
    intro X
    change A (LieGroups.lieExp X) ∈ MulAction.stabilizer (V ≃ₗ[ℂ] V) N
    rw [Submodule.mem_stabilizer_submodule_iff_map_eq]
    change N.map (ρ (LieGroups.lieExp X)) = N
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hInvExp X v hv
    · intro v hv
      refine ⟨ρ (LieGroups.lieExp (-X)) v, hInvExp (-X) v hv, ?_⟩
      rw [LieGroups.lieExp_neg, ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_apply]
  intro g v hv
  have hg : g ∈ S := hS ▸ Subgroup.mem_top g
  change A g ∈ MulAction.stabilizer (V ≃ₗ[ℂ] V) N at hg
  have he := Submodule.mem_stabilizer_submodule_iff_map_eq.mp hg
  change N.map (ρ g) = N at he
  rw [← he]
  exact ⟨v, hv, rfl⟩

/-- An irreducible representation of a connected Lie group has irreducible
actual complexified differentiated action on its original vector space.

Blueprint: unitary_shimura.finite_representation_irreducibility
-/
theorem isIrreducible_complexifiedFiniteRepresentation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    let d := complexifiedFiniteRepresentationLieHom hV ρ hρ
    letI : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V d
    letI : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V d
    LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := by
  intro d
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V d
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V d
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  apply LieModule.IsIrreducible.mk
  intro N hN
  have hND (X : GroupLieAlgebra I K) (v : V) (hv : v ∈ N) :
      finiteRepresentationDifferential hV ρ hρ X v ∈ N := by
    have hm := N.lie_mem (x := (1 : ℂ) ⊗ₜ[ℝ] X) hv
    change complexifiedFiniteRepresentationDifferential hV ρ hρ ((1 : ℂ) ⊗ₜ[ℝ] X) v ∈ N at hm
    simpa only [complexifiedFiniteRepresentationDifferential_tmul, one_smul] using hm
  let P : Subrepresentation ρ :=
    ⟨N.toSubmodule, fun g v hv ↦
      submodule_invariant_of_finiteRepresentationDifferential hV ρ hρ N.toSubmodule hND g v hv⟩
  rcases eq_bot_or_eq_top P with hP | hP
  · have he : N = ⊥ := by
      apply LieSubmodule.toSubmodule_injective
      exact congrArg Subrepresentation.toSubmodule hP
    exact (hN he).elim
  · apply LieSubmodule.toSubmodule_injective
    exact congrArg Subrepresentation.toSubmodule hP

end Langlands.RealCoveringGroups
