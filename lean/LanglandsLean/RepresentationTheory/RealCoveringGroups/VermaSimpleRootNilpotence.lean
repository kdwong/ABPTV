import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingLocalNilpotence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.Lie.Weights.Chain

/-!
# Local nilpotence for the two root spaces

A lowering power in the defining submodule and the trivial positive inducing action imply local nilpotence on both simple root spaces of the quotient.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A lowering power in the defining submodule and the trivial positive inducing action imply local nilpotence on both simple root spaces of the quotient.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_pow_zero_for_root_spaces_on_lieInduced_quotient
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (p : positiveRootSubalgebra h H ≤ b) (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hd : ∀ X : positiveRootSubalgebra h H,
      d ((positiveRootSubalgebra h H).inclusion p X) 1 = 0)
    (N : Submodule U (compactLieInducedModule b d))
    (α : h.root) (hα : 0 < (α.1 H).re)
    (F : g) (hF : F ≠ 0) (hFr : F ∈ rootSpace h (-(α.1 : h → ℂ)))
    (m : ℕ) (hm : (ι F : U) ^ m • compactLieInducedGenerator b d 1 ∈ N)
    (X : g) (hX : X ∈ rootSpace h (α.1 : h → ℂ) ∨ X ∈ rootSpace h (-(α.1 : h → ℂ)))
    (v : compactLieInducedModule b d ⧸ N) :
    ∃ n : ℕ, (ι X : U) ^ n • v = 0 := by
  let a : Module.Dual ℂ h := α.1
  let j := compactLieInducedGenerator b d
  have han : (a : h → ℂ) ≠ 0 := h.isNonZero_coe_root α
  rcases hX with hX | hX
  · have hnil := LieAlgebra.isNilpotent_ad_of_mem_rootSpace (K := ℂ) (L := g) h han hX
    have hp : X ∈ positiveRootSubalgebra h H := by
      change X ∈ ⨆ β : Module.Dual ℂ h, ⨆ (_ : 0 < (β H).re), rootSpace h (β : h → ℂ)
      exact LieSubmodule.mem_iSup_of_mem a (LieSubmodule.mem_iSup_of_mem hα hX)
    let Xp : positiveRootSubalgebra h H := ⟨X, hp⟩
    have he := compactLieInducedGenerator_intertwines b d ((positiveRootSubalgebra h H).inclusion p Xp) 1
    rw [hd Xp, map_zero] at he
    have hz : (ι X : U) ^ 1 • j 1 ∈ N := by
      rw [pow_one, show (ι X : U) • j 1 = 0 from he]
      exact N.zero_mem
    exact exists_enveloping_pow_smul_eq_zero_on_lieInduced_quotient b d N X hnil 1 hz v
  · have hnil := LieAlgebra.isNilpotent_ad_of_mem_rootSpace (K := ℂ) (L := g) h (neg_ne_zero.mpr han) hX
    let P := IsKilling.rootSystem h
    let β : h.root := P.reflectionPerm α α
    have hβ : (β.1 : Module.Dual ℂ h) = -a := by
      change P.root (P.reflectionPerm α α) = -P.root α
      rw [P.root_reflectionPerm, P.reflection_apply_self]
    have hdim : Module.finrank ℂ (rootSpace h (-(α.1 : h → ℂ))) = 1 := by
      have he := IsKilling.finrank_rootSpace_eq_one β.1 (h.isNonZero_coe_root β)
      change Module.finrank ℂ (rootSpace h (((β.1 : Module.Dual ℂ h)) : h → ℂ)) = 1 at he
      rw [hβ] at he
      exact he
    have hspan : ℂ ∙ F = (rootSpace h (-(α.1 : h → ℂ))).toSubmodule := by
      apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hFr)
      rw [finrank_span_singleton hF]
      exact hdim.symm
    have hXs : X ∈ ℂ ∙ F := hspan.symm ▸ hX
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hXs
    have hpow : (ι X : U) ^ m • j 1 ∈ N := by
      rw [← hc, map_smul, smul_pow, smul_assoc]
      exact (N.restrictScalars ℂ).smul_mem _ hm
    exact exists_enveloping_pow_smul_eq_zero_on_lieInduced_quotient b d N X hnil m hpow v

end Langlands.RealCoveringGroups
