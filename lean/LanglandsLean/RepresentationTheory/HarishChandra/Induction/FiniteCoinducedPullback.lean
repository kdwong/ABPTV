import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinducedPullback
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedActionReparametrization

/-!
# Finite vectors for the original coinduced pullback

The actual inverse-image acting subgroup surjects onto the original one.
The original coinduced equivalence therefore preserves and reflects finite
orbit spans for these two actions.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- The original coinduced equivalence preserves finite vectors for an acting
subgroup and its actual inverse image under a surjective homomorphism.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem mem_kFiniteVectors_coinducedPullback_iff
    {E G V : Type*} [Group E] [Group G] [AddCommGroup V] [Module ℂ V]
    (p : E →* G) (hp : Function.Surjective p) (B : Subgroup G)
    (σ : Representation ℂ B V)
    (e : Representation.Equiv ((Representation.coind B.subtype σ).comp p)
      (Representation.coind (B.comap p).subtype (σ.comp (p.subgroupComap B))))
    (K : Subgroup G) (f : Representation.coindV B.subtype σ) :
    e f ∈ kFiniteVectors ((Representation.coind (B.comap p).subtype
        (σ.comp (p.subgroupComap B))).comp (K.comap p).subtype) ↔
      f ∈ kFiniteVectors ((Representation.coind B.subtype σ).comp K.subtype) := by
  let q := p.subgroupComap K
  have hq : Function.Surjective q := by
    intro k
    obtain ⟨x, hx⟩ := hp (k : G)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change p x ∈ K
    rw [hx]
    exact k.property
  let ρ := (Representation.coind B.subtype σ).comp K.subtype
  let τ := (Representation.coind (B.comap p).subtype
    (σ.comp (p.subgroupComap B))).comp (K.comap p).subtype
  let eK : Representation.Equiv (ρ.comp q) τ :=
    Representation.Equiv.mk e.toLinearEquiv
      (fun k ↦ e.toIntertwiningMap.isIntertwining' (k : E))
  change eK f ∈ kFiniteVectors τ ↔ f ∈ kFiniteVectors ρ
  constructor
  · intro hf
    have h := map_mem_kFiniteVectors (ρ := τ) (τ := ρ.comp q)
      eK.symm.toIntertwiningMap (v := eK f) hf
    have hf' : f ∈ kFiniteVectors (ρ.comp q) := (eK.symm_apply_apply f) ▸ h
    exact (mem_kFiniteVectors_comp_iff_of_surjective ρ q hq f).mp hf'
  · intro hf
    have hf' := (mem_kFiniteVectors_comp_iff_of_surjective ρ q hq f).mpr hf
    exact map_mem_kFiniteVectors eK.toIntertwiningMap hf'

end Langlands.RealCoveringGroups
