import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothSymmetricPower

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {g K : Type*} [LieRing g] [LieAlgebra ℂ g] [Group K]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
/-- Symmetrization intertwines an algebra automorphism and the action
induced by its restriction to the Lie algebra generators.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem enveloping_symmetrization_intertwines
    (n : ℕ) (S : Sym[ℂ]^n g →ₗ[ℂ] U)
    (hS : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) =
      (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n), ((List.ofFn (v ∘ e)).map ⇑ι).prod)
    (r : Representation ℂ K g) (σ : K → U ≃ₐ[ℂ] U)
    (hσ : ∀ t X, σ t (ι X) = ι (r t X))
    (R : Representation ℂ K (Sym[ℂ]^n g))
    (hR : ∀ t (v : Fin n → g), R t (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (r t ∘ v)) :
    ∀ t a, σ t (S a) = S (R t a) := by
  classical
  intro t a
  have he : (σ t).toAlgHom.toLinearMap.comp S = S.comp (R t) := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
    intro v
    change σ t (S (SymmetricPower.tprod ℂ v)) = S (R t (SymmetricPower.tprod ℂ v))
    rw [hS, hR, hS, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, hσ]
  exact LinearMap.congr_fun he a

end Langlands.RealCoveringGroups
