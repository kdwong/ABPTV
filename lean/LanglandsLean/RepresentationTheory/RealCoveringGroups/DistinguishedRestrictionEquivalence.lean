import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSubquotientEquivalence

/-!
# Distinguished restriction equivalences for prescribed actions

The assertion quantifies over the original submodules and quotients for the
two prescribed ambient representations. It requires equivalences preserving
both the restricted compact action and the original complex Lie action.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W U : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : Subgroup K) (π : Representation ℂ H W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
  (μ : Representation ℂ K U)

local instance (Q : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup Q :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) Q
local instance (Q : Submodule (jointActionAlgebra π τ) W) : AddCommGroup Q :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) Q

local notation "A" => jointActionAlgebra ρ σ
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ σ
local notation "κ₀" => jointActionCompactHom π τ

/-- Every prescribed-type simple subquotient restricts to every spherical
simple subquotient of the other fixed ambient representation, by an
equivalence intertwining the compact and complex Lie actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
def HasDistinguishedSubquotientRestrictionEquivalences : Prop :=
  ∀ (Q : Submodule A V) (N : Submodule A Q) (_hQ : IsSimpleModule A (Q ⧸ N))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (Q ⧸ N))) (_hf : f ≠ 0)
    (Q₀ : Submodule B W) (N₀ : Submodule B Q₀) (_hQ₀ : IsSimpleModule B (Q₀ ⧸ N₀))
    (w : Representation.invariants (algebraActionRepresentation κ₀ (Q₀ ⧸ N₀))) (_hw : w ≠ 0),
    ∃ e : Representation.Equiv ((algebraActionRepresentation κ (Q ⧸ N)).comp H.subtype)
        (algebraActionRepresentation κ₀ (Q₀ ⧸ N₀)),
      ∀ (X : g) (v : Q ⧸ N), e (jointActionModuleLieHom ρ σ (Q ⧸ N) X v) =
        jointActionModuleLieHom π τ (Q₀ ⧸ N₀) X (e v)

/-- The original restriction equivalence gives the full quantified
distinguished-subquotient assertion when the target is smooth locally
finite with one-dimensional fixed space and the prescribed type is trivial
on the normal subgroup of finite index.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedSubquotientRestrictionEquivalences_of_restriction_equiv
    [H.Normal] [H.FiniteIndex]
    {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace C] {I : ModelWithCorners ℝ E C}
    [TopologicalSpace K] [ChartedSpace C H]
    [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (eV : Representation.Equiv (ρ.comp H.subtype) π)
    (heV : ∀ X v, eV (σ X v) = τ X (eV v))
    (hπ : IsSmoothLocallyFinite (I := I) π) (hdim : Module.finrank ℂ π.invariants = 1)
    (hμ : ∀ (k : H) u, μ k u = u) :
    HasDistinguishedSubquotientRestrictionEquivalences ρ σ H π τ μ := by
  intro Q N hQ f hf Q₀ N₀ hQ₀ w hw
  exact exists_equiv_spherical_subquotient_of_restriction_equiv
    ρ σ H π τ adj hcov eV heV hπ hdim μ hμ Q N hQ f hf Q₀ N₀ hQ₀ w hw

end Langlands.RealCoveringGroups
