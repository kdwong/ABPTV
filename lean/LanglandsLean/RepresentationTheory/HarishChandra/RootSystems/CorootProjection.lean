import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables

/-! # Complex coroots modulo the compact directions -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}
  {η T : Type*} [AddCommGroup T] [Module ℂ T]
  {Φ : RootPairing η ℂ (Dual ℂ T) T} {B : Φ.Base}

local notation "D" => (Dual ℝ X × Dual ℝ X)

/-- Each simple complex coroot projects into the positive restricted coroot cone.

Blueprint: unitary_shimura.coroot_projection
-/
structure IsCorootProjection (b : R.Base) (B : Φ.Base) (Z : D → T) (U : Set T) : Prop where
  sub : ∀ y y', Z (y-y',0) = Z (y,0) - Z (y',0)
  project : ∀ k ∈ B.support, ∃ c : b.support → ℝ, (∀ i, 0 ≤ c i) ∧
    Φ.coroot k - ∑ i, (c i : ℂ) • Z (R.coroot' i,0) ∈ U

end Langlands.RealCoveringGroups.StandardIntegral
