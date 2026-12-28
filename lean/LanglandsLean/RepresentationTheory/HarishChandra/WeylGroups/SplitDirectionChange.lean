import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.ChangeCompactDirections

/-! # Change of compact directions in split coordinates -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable {I : Type*} [Fintype I] (S : SplitCartan P Δ Z) (Y : I → P.group.Lie)
  (hr : ∀ i, Y i ∈ Submodule.span ℝ (Set.range Z))
  (hc : ∀ V : P.group.Lie, V ∈ Submodule.span ℂ (Set.range Y))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same split Cartan with a different family of real compact directions.

Blueprint: unitary_shimura.split_direction_change
-/
def SplitCartan.changeDirections : SplitCartan P Δ Y where
  compact := S.compact.changeDirections Y hr (fun j ↦ hc (Z j))
  p := S.p
  t := S.t
  decompose := S.decompose
  orthogonal := S.orthogonal
  bracket := S.bracket
  span := by
    intro V
    obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hc V)
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,?_⟩
    rw [← h,map_sum]
    simp only [map_smul]
  stable := S.stable
  sub := S.sub
  abelian := S.abelian
  A := S.A
  split := S.split
  regular := S.regular
  n := S.n
  f := S.f
  spans := S.spans
  β := S.β
  weights := S.weights
  d := S.d
  ω := S.ω
  dominant := S.dominant
  metric := S.metric
  real := S.real
  normalizer := S.normalizer

/-- The split embedding is unchanged.

Blueprint: unitary_shimura.split_direction_change
-/
theorem SplitCartan.changeDirections_A : (S.changeDirections Y hr hc).A = S.A := rfl

/-- The compact inclusion is unchanged.

Blueprint: unitary_shimura.split_direction_change
-/
theorem SplitCartan.changeDirections_apply (k : S.compact.L) :
    (S.changeDirections Y hr hc).compact.a k = S.compact.a k := rfl

end Langlands.RealCoveringGroups.StandardIntegral
