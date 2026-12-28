import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothRepresentationRestriction
import LieGroups.HomomorphismLieAlgebra

/-!
# The actual original finite differential under a smooth homomorphism

The chain rule is applied to the original orbit maps in their existing
finite coordinate equivalence. The result uses the actual group map and
its actual identity differential.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Differentiating the original pullback action gives the original
orbit differential composed with the actual group-map differential.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem finiteRepresentationDifferential_comp_hom
    {E H E' H' G G' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup I' ∞ G']
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (p : G' →* G) (hp : ContMDiff I' I ∞ p) (X : GroupLieAlgebra I' G') :
    finiteRepresentationDifferential hV (ρ.comp p) (hρ.comp p hp) X =
      finiteRepresentationDifferential hV ρ hρ
        (LieGroups.homLieDifferential (I := I') (J := I) p X) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hs := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ
  ext v
  apply e.injective
  rw [finiteRepresentationDifferential_apply, finiteRepresentationDifferential_apply,
    finiteOrbitDerivative_map hV (ρ.comp p) e (hρ.comp p hp),
    finiteOrbitDerivative_map hV ρ e hρ]
  change mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ)
    ((fun g : G ↦ e (ρ g v)) ∘ p) 1 X = _
  have h := mfderiv_comp_apply_of_eq (I := I') (I' := I)
    (I'' := 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ))
    (x := (1 : G')) (y := (1 : G)) (f := p) (g := fun g : G ↦ e (ρ g v))
    ((hs v).mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)) (map_one p) X
  change mfderiv I' 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ)
      ((fun g : G ↦ e (ρ g v)) ∘ p) 1 X =
    mfderiv I 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ) (fun g : G ↦ e (ρ g v)) 1
      (LieGroups.homLieDifferential (I := I') (J := I) p X) at h
  exact h

end Langlands.RealCoveringGroups
