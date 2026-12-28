import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanKillingLengths

/-! # Compatibility of Killing forms along a Lie ideal -/

noncomputable section

open LieModule LieAlgebra

namespace Langlands.HarishChandra.Jacquet

variable {s g : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The trace of the adjoint product on the complementary centralizer vanishes.

Blueprint: harish_chandra.ideal_killing
-/
theorem ideal_killing (j : s →ₗ⁅ℂ⁆ g) (hi : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0) (X Y : s) :
    killingForm ℂ g (j X) (j Y) = killingForm ℂ s X Y := by
  obtain ⟨p,hp⟩ := j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hp' (Z) : p (j Z) = Z := LinearMap.congr_fun hp Z
  let A := (ad ℂ g (j X)).comp (ad ℂ g (j Y))
  have h₁ : j.toLinearMap.comp (p.comp A) = A := by
    apply LinearMap.ext
    intro Z
    obtain ⟨W,hW⟩ := hj Z
    have hw : ⁅j Y,Z⁆ = j ⁅Y,W⁆ := by
      have he := hW Y
      rw [sub_lie,sub_eq_zero] at he
      rw [j.map_lie,← lie_skew,he,lie_skew]
    change j (p ⁅j X,⁅j Y,Z⁆⁆) = ⁅j X,⁅j Y,Z⁆⁆
    rw [hw,← j.map_lie,hp']
  have h₂ : (p.comp A).comp j.toLinearMap = (ad ℂ s X).comp (ad ℂ s Y) := by
    apply LinearMap.ext
    intro Z
    change p ⁅j X,⁅j Y,j Z⁆⁆ = ⁅X,⁅Y,Z⁆⁆
    rw [← j.map_lie,← j.map_lie,hp']
  change LinearMap.trace ℂ g A = LinearMap.trace ℂ s ((ad ℂ s X).comp (ad ℂ s Y))
  rw [← h₂,LinearMap.trace_comp_comm' j.toLinearMap (p.comp A),h₁]

end Langlands.HarishChandra.Jacquet
