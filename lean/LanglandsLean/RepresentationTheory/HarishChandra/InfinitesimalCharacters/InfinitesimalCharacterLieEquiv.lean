import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacters
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-! # Infinitesimal characters under a Lie algebra equivalence -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g h W : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup W] [Module ℂ W]

local notation "U(" g ")" => UniversalEnvelopingAlgebra ℂ g
local notation "Z(" g ")" => Subalgebra.center ℂ (U(g))

/-- An enveloping algebra equivalence carries the center into the center.

Blueprint: unitary_shimura.infinitesimal_character
-/
def envelopingCenterMapOfLieEquiv (e : g ≃ₗ⁅ℂ⁆ h) : Z(g) →ₐ[ℂ] Z(h) := by
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  refine (E.toAlgHom.comp (Z(g)).val).codRestrict (Z(h)) ?_
  intro z
  apply Subalgebra.mem_center_iff.mpr
  intro y
  obtain ⟨x, rfl⟩ := E.surjective y
  exact (map_mul E x (z : U(g))).symm.trans
    ((congrArg E ((Subalgebra.mem_center_iff.mp z.property) x)).trans (map_mul E (z : U(g)) x))

set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal character of a transported action is its
composition with the induced map of enveloping centers.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem HasInfinitesimalCharacter.comp_lieEquiv
    (e : g ≃ₗ⁅ℂ⁆ h) {d : h →ₗ⁅ℂ⁆ Module.End ℂ W}
    {χ : Z(h) →ₐ[ℂ] ℂ} (hχ : HasInfinitesimalCharacter d χ) :
    HasInfinitesimalCharacter (d.comp e.toLieHom) (χ.comp (envelopingCenterMapOfLieEquiv e)) := by
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  have he : (UniversalEnvelopingAlgebra.lift ℂ d).comp E.toAlgHom =
      UniversalEnvelopingAlgebra.lift ℂ (d.comp e.toLieHom) := by
    apply (UniversalEnvelopingAlgebra.lift_unique ℂ _ _).mp
    funext X
    change UniversalEnvelopingAlgebra.lift ℂ d (E (UniversalEnvelopingAlgebra.ι ℂ X)) = d (e X)
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
  intro z w
  have hz := hχ (envelopingCenterMapOfLieEquiv e z) w
  change (UniversalEnvelopingAlgebra.lift ℂ d) (E (z : U(g))) w =
    χ (envelopingCenterMapOfLieEquiv e z) • w at hz
  have hz' := DFunLike.congr_fun (DFunLike.congr_fun he (z : U(g))) w
  exact hz'.symm.trans hz

end Langlands.RealCoveringGroups
