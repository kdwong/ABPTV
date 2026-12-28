import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEigenforms
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate

/-! # Comparison on ordinary coinvariants in the two opposite directions -/

noncomputable section

open Langlands.RealCoveringGroups Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ End ℂ V} {P : HarishChandraPair K g}

/-- An exponent at the opposite grading implies an exponent on the
same lower ray in the finite dual. The latter exponent is tested on
the quotient by the annihilator of the submodule.

Blueprint: harish_chandra.opposite_exponents
-/
def OppositeExponents (h : IsGKModule P ρ σ) (M N : Set g) (a : g) (χ : ℂ) : Prop :=
  ∀ C : Subrepresentation (joint ρ σ),
    eigenforms C.toRepresentation ((fun X ↦ FreeMonoid.of (.inr X)) '' M)
      (FreeMonoid.of (.inr (-a))) χ ≠ ⊥ →
    ∃ t : ℝ, 0 ≤ t ∧ ∃ f : Dual ℂ (finitePart ρ.dual).toSubmodule, f ≠ 0 ∧
      (∀ v : (finitePart ρ.dual).toSubmodule, (∀ y ∈ C, v.val y = 0) → f v = 0) ∧
      (∀ v ∈ power (dualLie h '' N) 1, f v = 0) ∧
      ∀ v, f (dualLie h a v) = (χ - t) • f v

/-- Quotienting by a subspace evaluating onto the inducing space
removes the entire specified lower ray of ordinary exponents.

Blueprint: harish_chandra.opposite_exponents
-/
theorem no_quotient_exponent {D E : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] {A : End ℂ D} {N : Set (End ℂ D)}
    {χ : ℂ} {q : D →ₗ[ℂ] E} (hb : ExcludesRay A N χ (LinearMap.ker q))
    {t : ℝ} (ht : 0 ≤ t) (f : Dual ℂ D)
    (hu : ∀ x : E, ∃ v : D, f v = 0 ∧ q v = x)
    (hn : ∀ v ∈ power N 1, f v = 0)
    (he : ∀ v, f (A v) = (χ - t) • f v) : f = 0 := by
  obtain ⟨p,hp,ha⟩ := hb
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨w,hw,hq⟩ := hu (q v)
  have hz := hn _ (ha (v-w) (LinearMap.mem_ker.mpr (by rw [map_sub,hq,sub_self])))
  rw [polynomial_weight he,map_sub,hw,sub_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_left (hp t ht)

end Langlands.HarishChandra.Jacquet
