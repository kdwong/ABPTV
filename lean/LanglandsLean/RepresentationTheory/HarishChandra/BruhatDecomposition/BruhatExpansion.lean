import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedHalfSum
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion

/-! # Generation of Bruhat quotients by shifted Levi maps -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet

variable {ι X Y E D : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
  (P : RootPairing ι ℝ X Y) (b : P.Base) (J : Set ι)
  (m : ι → ℝ) (ξ ρM : X) (x : Dual ℝ X)
  (H : Dual ℝ X → End ℂ E) (N : Set (End ℂ E)) (A : End ℂ D)

/-- A lift of a shifted map on the minimal Levi torsion to a successive
quotient. Only the real part of the shift is prescribed.

Blueprint: unitary_shimura.bruhat_expansion
-/
def IsShiftedLeviMap (U : Submodule ℂ (Dual ℂ D)) (j : Dual ℂ E →ₗ[ℂ] Dual ℂ D) : Prop :=
  ∃ (w : P.weylGroup) (β : ι → ℕ) (δ : ℂ),
    (∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J)) ∧
    (∀ i, β i ≠ 0 → b.IsPos i) ∧
    (w ≠ 1 ∨ ∃ i, β i ≠ 0 ∧ P.root i ∉ Submodule.span ℝ (P.root '' J)) ∧
    δ.re = x (w • (ξ - (restrictedHalfSum P b m - ρM))) - x (inversionShift P b m w) -
      (∑ i, (β i : ℝ) * x (P.root i)) ∧
    ∀ f ∈ torsion N, (-A.dualMap) (j f) -
      j ((-(H (x.comp (P.weylGroupRootRep w))).dualMap) f) - δ • j f ∈ U

/-- The generation part of the Bruhat filtration. The order zero term
on the closed cell vanishes on the evaluation kernel.

Blueprint: unitary_shimura.bruhat_expansion
-/
def HasBruhatExpansion (N₀ : Set (End ℂ D)) (U : Submodule ℂ D) : Prop :=
  ∃ (F : ℕ → Submodule ℂ (Dual ℂ D)) (s : ℕ),
    torsion N₀ ≤ F s ∧ (∀ f ∈ F 0, ∀ v ∈ U, f v = 0) ∧
    (∀ i ≤ s, ∀ f ∈ F i, (-A.dualMap) f ∈ F i) ∧
    ∀ i < s, F i ≤ F (i+1) ∧ F (i+1) ≤ F i ⊔
      ⨆ j : {j // IsShiftedLeviMap P b J m ξ ρM x H N A (F i) j}, (torsion N).map j.val

end Langlands.RealCoveringGroups
