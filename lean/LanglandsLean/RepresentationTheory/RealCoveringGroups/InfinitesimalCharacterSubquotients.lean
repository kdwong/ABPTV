import Mathlib.LinearAlgebra.Quotient.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters

/-!
# Infinitesimal characters of subquotients

A subquotient for the joint action of the compact group and Lie algebra
inherits the infinitesimal character under the induced Lie action.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} {V : Type u} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}

local instance infinitesimalCharacterSubmoduleAddCommGroup (S : Submodule (jointActionAlgebra ρ d) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := V) S

set_option backward.isDefEq.respectTransparency false in
/-- A subquotient for the joint compact and Lie actions inherits the
infinitesimal character of the ambient Lie action. -/
theorem HasInfinitesimalCharacter.of_jointAction_subquotient
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d χ)
    (S : Submodule (jointActionAlgebra ρ d) V)
    (N : Submodule (jointActionAlgebra ρ d) S) :
    HasInfinitesimalCharacter (jointActionModuleLieHom ρ d (S ⧸ N)) χ := by
  let A := jointActionAlgebra ρ d
  let F := UniversalEnvelopingAlgebra.lift ℂ (jointActionLieHom ρ d)
  have hF (W : Type u) [AddCommGroup W] [Module ℂ W] [Module A W]
      [IsScalarTower ℂ A W] :
      UniversalEnvelopingAlgebra.lift ℂ (jointActionModuleLieHom ρ d W) =
        (Algebra.lsmul ℂ ℂ W : A →ₐ[ℂ] Module.End ℂ W).comp F := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ (jointActionModuleLieHom ρ d W)
        (UniversalEnvelopingAlgebra.ι ℂ x) =
      (Algebra.lsmul ℂ ℂ W : A →ₐ[ℂ] Module.End ℂ W)
        (F (UniversalEnvelopingAlgebra.ι ℂ x))
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    dsimp only [F]
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hV : jointActionModuleLieHom ρ d V = d := by
    ext x v
    rfl
  intro z v
  obtain ⟨s, rfl⟩ := N.mkQ_surjective v
  have hs : F (z : UniversalEnvelopingAlgebra ℂ g) • s = χ z • s := by
    apply Subtype.ext
    have hv : UniversalEnvelopingAlgebra.lift ℂ (jointActionModuleLieHom ρ d V)
        (z : UniversalEnvelopingAlgebra ℂ g) (s : V) = χ z • (s : V) := by
      rw [hV]
      exact hχ z s
    rw [hF V] at hv
    exact hv
  rw [hF (S ⧸ N)]
  change F (z : UniversalEnvelopingAlgebra ℂ g) • N.mkQ s = χ z • N.mkQ s
  rw [← map_smul, hs]
  rfl

end Langlands.RealCoveringGroups
