import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import Mathlib.RepresentationTheory.Basic

/-!
# Extension of the original compact Cartan representation

A representation trivial on the compact Cartan intersection with the ambient
identity component descends to the ambient component quotient. Its pullback
to the original compact subgroup restricts to the prescribed representation.
-/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

/-- A representation of a subgroup meeting every ambient component extends
to the original compact subgroup when it is trivial on the intersection with
the ambient identity component. The extension has the same vector space and
is trivial on the compact intersection with that component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactRepresentation_of_trivial_on_ambientIdentityComponent
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (K M : Subgroup G) (hMK : M ≤ K)
    (hmeet : ∀ g : G, ∃ x : M, (x : G) ∈ connectedComponent g)
    (δ : Representation ℂ M V)
    (hδ : ∀ x : M, (x : G) ∈ Subgroup.connectedComponentOfOne G → δ x = 1) :
    ∃ μ : Representation ℂ K V,
      μ.comp (Subgroup.inclusion hMK) = δ ∧
      ∀ l : (Subgroup.connectedComponentOfOne G).comap K.subtype, μ (l : K) = 1 := by
  let S := Subgroup.connectedComponentOfOne G
  let : S.Normal := connectedComponentOfOne_normal G
  let q := QuotientGroup.mk' S
  let qM := q.comp M.subtype
  have hsurj : Function.Surjective qM :=
    surjective_componentQuotient_of_meets_components M hmeet
  have hker : qM.ker ≤ δ.ker := by
    intro x hx
    apply hδ
    apply (QuotientGroup.eq_one_iff _).mp
    exact MonoidHom.mem_ker.mp hx
  let e := QuotientGroup.quotientKerEquivOfSurjective qM hsurj
  let χ := (QuotientGroup.lift qM.ker δ hker).comp e.symm.toMonoidHom
  have hχ (x : M) : χ (qM x) = δ x := by
    have hx : e.symm (qM x) = (x : M ⧸ qM.ker) := e.symm_apply_eq.mpr rfl
    change QuotientGroup.lift qM.ker δ hker (e.symm (qM x)) = δ x
    rw [hx]
    rfl
  let μ := χ.comp (q.comp K.subtype)
  refine ⟨μ, ?_, ?_⟩
  · exact MonoidHom.ext hχ
  · intro l
    change χ (q (l : G)) = 1
    rw [show q (l : G) = 1 from (QuotientGroup.eq_one_iff _).mpr l.property, map_one]

end Langlands.RealCoveringGroups
