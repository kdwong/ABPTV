import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicity

/-! # Finite direct sums of normalizer invariants -/

noncomputable section

open DirectSum Representation
open scoped DirectSum

namespace Langlands.RealCoveringGroups

variable {k G ι : Type*} [Field k] [Group G] [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [(i : ι) → AddCommGroup (V i)] [(i : ι) → Module k (V i)]
  (H : Subgroup G) [H.Normal] (ρ : (i : ι) → Representation k G (V i))

set_option backward.isDefEq.respectTransparency false in
/-- Component projection identifies the quotient action on invariants
of a finite direct sum with the direct sum of the quotient actions. -/
def quotientInvariantsDirectSumEquiv :
    Representation.Equiv ((Representation.directSum ρ).quotientToInvariants H)
      (Representation.directSum (fun i ↦ (ρ i).quotientToInvariants H)) := by
  let U (i : ι) := ↥(invariants ((ρ i).comp H.subtype))
  let D := Representation.directSum ρ
  let T := ↥(invariants (D.comp H.subtype))
  let E := DirectSum.linearEquivFunOnFintype k ι V
  let F := DirectSum.linearEquivFunOnFintype k ι U
  have e (v : ∀ i, V i) (i : ι) : E.symm v i = v i :=
    congrFun (E.apply_symm_apply v) i
  let A : T ≃ₗ[k] (∀ i, U i) :=
    { toFun := fun x i ↦ ⟨x.val i, fun h ↦
        congrArg (fun y : ⨁ j, V j ↦ y i) (x.property h)⟩
      invFun := fun v ↦ ⟨E.symm (fun i ↦ (v i).val), fun h ↦ by
        apply DFinsupp.ext
        intro i
        change ρ i h.val (E.symm (fun j ↦ (v j).val) i) = E.symm (fun j ↦ (v j).val) i
        rw [e]
        exact (v i).property h⟩
      left_inv := fun x ↦ Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun v ↦ funext fun i ↦ Subtype.ext (e (fun j ↦ (v j).val) i)
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl }
  refine Representation.Equiv.mk (A.trans F.symm) ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  apply LinearMap.ext
  intro x
  apply F.injective
  funext i
  apply Subtype.ext
  change (F (F.symm (A (((Representation.directSum ρ).quotientToInvariants H)
      (QuotientGroup.mk g) x))) i).val =
    (F ((Representation.directSum (fun i ↦ (ρ i).quotientToInvariants H))
      (QuotientGroup.mk g) (F.symm (A x))) i).val
  rw [F.apply_symm_apply]
  change ρ i g (x.val i) = ρ i g ((F (F.symm (A x)) i).val)
  rw [F.apply_symm_apply]
  rfl

end Langlands.RealCoveringGroups
