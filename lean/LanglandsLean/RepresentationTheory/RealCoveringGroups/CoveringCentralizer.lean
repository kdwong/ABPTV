import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Centralizers under a homomorphism with finite kernel

For a connected subgroup, a commutator in a finite kernel is constant.
This compares the original centralizers without replacing either group.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The centralizer of the image of a connected subgroup pulls back to
the original centralizer under any homomorphism with finite kernel.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem centralizer_comap_image_eq_of_finite_ker
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [Group G] (p : E →* G) [Finite p.ker] (A : Subgroup E) [ConnectedSpace A] :
    (Subgroup.centralizer (p '' (A : Set E))).comap p =
      Subgroup.centralizer (A : Set E) := by
  ext x
  constructor
  · intro hx
    have hpx : p x ∈ Subgroup.centralizer (p '' (A : Set E)) := hx
    let f : A → p.ker := fun a ↦ ⟨(a : E) * x * (a : E)⁻¹ * x⁻¹, by
      apply MonoidHom.mem_ker.mpr
      have hc := (Subgroup.mem_centralizer_iff.mp hpx) (p (a : E))
        ⟨(a : E), a.property, rfl⟩
      simp only [map_mul, map_inv]
      rw [hc]
      simp [mul_assoc]⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact ((continuous_subtype_val.mul continuous_const).mul
        continuous_subtype_val.inv).mul continuous_const
    let : DiscreteTopology p.ker := inferInstance
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have heq : f ⟨a, ha⟩ = f 1 := (inferInstance : PreconnectedSpace A).constant hf
    have hc : a * x * a⁻¹ * x⁻¹ = 1 := by
      simpa [f] using congrArg Subtype.val heq
    have h := congrArg (fun y : E ↦ y * x * a) hc
    simpa [mul_assoc] using h
  · intro hx
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨a, ha, rfl⟩
    simpa only [map_mul] using congrArg p ((Subgroup.mem_centralizer_iff.mp hx) a ha)

end Langlands.RealCoveringGroups
