import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteComponentVectorCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Finitely many components from the original connected inducing kernel

The original connected kernel lies in the original identity component.
The original finite Cartan range therefore bounds the component quotient.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The original finite Cartan homomorphism with connected original
kernel gives finiteness of the original inducing component quotient.
Surjectivity of the finite Cartan map is not required.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finite_components_of_finite_character_connected_kernel
    {B M : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group M] [Finite M] (m : B →* M) [ConnectedSpace m.ker] :
    Finite (B ⧸ Subgroup.connectedComponentOfOne B) := by
  let C := Subgroup.connectedComponentOfOne B
  let : C.Normal := connectedComponentOfOne_normal B
  have hker : m.ker ≤ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : m.ker) ∈ connectedComponent (1 : m.ker) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    exact continuous_subtype_val.mapsTo_connectedComponent (1 : m.ker) hmem
  let : Finite (B ⧸ m.ker) :=
    Finite.of_injective (QuotientGroup.quotientKerEquivRange m)
      (QuotientGroup.quotientKerEquivRange m).injective
  let q : (B ⧸ m.ker) →* (B ⧸ C) :=
    QuotientGroup.map m.ker C (MonoidHom.id B) hker
  have hq : Function.Surjective q :=
    QuotientGroup.map_surjective_of_surjective m.ker C (MonoidHom.id B)
      (by simpa only [MonoidHom.id_apply, Function.comp_def] using
        (QuotientGroup.mk_surjective : Function.Surjective (QuotientGroup.mk : B → B ⧸ C)))
      hker
  exact Finite.of_surjective q hq

end Langlands.RealCoveringGroups
