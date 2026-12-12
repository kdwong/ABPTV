import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanRootComparison

/-!
# Roots of the original reductive Cartan over characteristic zero

Home node: unitary_shimura.reductive_cartan_root_system.
Restriction of roots, restriction of their span, and transport of the canonical
derived root system use the same Cartan restriction over the ground field.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RootData

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [HasCentralRadical F L]
  (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]

local notation "D" => derivedSeries F L 1
local notation "b" => a.comap (derivedSeries F L 1).incl

local instance reductiveDerivedCartanIsCartan :
    (a.comap (derivedSeries F L 1).incl).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries a

local instance reductiveDerivedCartanTriangularizable :
    IsTriangularizable F b D := isTriangularizable_comap_ideal a D

local instance reductiveDerivedCartanKilling : IsKilling F D := isKilling_derivedSeries

/-- Restriction to the actual derived Cartan bijects the original roots.

Blueprint: unitary_shimura.reductive_cartan_root_system
-/
theorem exists_rootEquiv_derivedCartan_of_hasCentralRadical :
    ∃ q : a.root ≃ (a.comap (derivedSeries F L 1).incl).root,
      ∀ (i : a.root) (x : a.comap (derivedSeries F L 1).incl),
        (q i).1 x = i.1 ⟨x.1.1, x.2⟩ := by
  exact CartanRestriction.root_restriction_equiv a

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Restriction identifies the span of the original roots with the dual of
the derived Cartan. The roots may be expressed in any identified Cartan
coordinates.

Blueprint: unitary_shimura.reductive_cartan_root_system
-/
theorem exists_rootSpanEquiv_dual_derivedCartan_of_hasCentralRadical (e : V ≃ₗ[F] a)
    (S : Set (Module.Dual F V))
    (hS : S = Set.range fun i : a.root ↦ (i.1 : a →ₗ[F] F).comp e.toLinearMap) :
    ∃ E : Submodule.span F S ≃ₗ[F] Module.Dual F ↥b,
      ∀ (f : Submodule.span F S) (x : ↥b), E f x = (f : Module.Dual F V) (e.symm ⟨x.1.1, x.2⟩) := by
  exact CartanRestriction.root_span_equiv a e S hS

/-- The roots of the prescribed Cartan span the root system of the derived algebra,
with the original root and coroot evaluations.

Blueprint: unitary_shimura.reductive_cartan_root_system
-/
theorem exists_rootSystem_on_ambientRootSpan_of_hasCentralRadical (e : V ≃ₗ[F] a)
    (S : Set (Module.Dual F V))
    (hS : S = Set.range fun i : a.root ↦ (i.1 : a →ₗ[F] F).comp e.toLinearMap) :
    ∃ q : a.root ≃ (b).root,
      (∀ (i : a.root) (x : ↥b), (q i).1 x = i.1 ⟨x.1.1, x.2⟩) ∧
      ∃ Q : RootPairing a.root F ↥(Submodule.span F S) ↥b,
        Q.IsRootSystem ∧ Q.IsCrystallographic ∧ Q.IsReduced ∧
        (∀ i, (Q.root i : Module.Dual F V) = (i.1 : a →ₗ[F] F).comp e.toLinearMap) ∧
        (∀ i f, let H := IsKilling.coroot (q i).1
          Q.coroot' i f = (f : Module.Dual F V) (e.symm ⟨H.1.1, H.2⟩)) := by
  exact CartanRestriction.root_system_on_span a e S hS

end Langlands.RealCoveringGroups
