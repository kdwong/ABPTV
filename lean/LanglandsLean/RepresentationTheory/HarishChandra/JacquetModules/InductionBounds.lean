import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InductionTraces
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedBounds

/-! # Bounds on all ordinary exponents of normalized induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {H K p q l g E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (A : Splitting e q) (B : Splitting e p)
  (ν : LieCharacter ℂ l) {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible]
  {a : l}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hτ


variable {u n : Type*} [LieRing u] [LieAlgebra ℂ u] [LieRing n] [LieAlgebra ℂ n]
  {i : u →ₗ⁅ℂ⁆ g} {H₀ Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  {C : Submodule ℂ g} {B₀ : Finset g}

set_option maxHeartbeats 1600000 in
/-- One bounded interval suffices for all submodule exponents of this
induction, with arbitrary invariant inducing parameter.

Blueprint: harish_chandra.induction_bounds
-/
theorem induction_bounds (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (hk : ∀ Z, killingForm ℂ g (e.b a) (P.embedding Z) = 0)
    (hs : ∀ k, (∀ X, killingForm ℂ g (e.b a) (P.adjoint k X) =
      killingForm ℂ g (e.b a) X) → ∃ h, k = e.i h)
    (hθ : ∃ s : Submodule ℂ g, (∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y) ∧
      ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z)
    (hI : Osborne.IsIwasawa P i C H₀ B₀) (hR : Osborne.IsRegularRefinement i H₀ Δ S j) :
    ∃ b c : ℝ, Jacquet.HasBoundedExponents (I).compact (I).differential i H₀ b c := by
  have hj := regular_restriction (G := P.group) (D := Q.group) e.i e.pull e.point
  have ha := finite_multiplicities P e.i A.j A.r ν τ d A.sum hj Q.reductive had
  refine hR.bounded hI (I).compatible ha ?_
  intro ι _ _ T hT r _
  exact induction_traces A B ν hτ ho hν hν₀ had hk hs hθ T hT r

end Langlands.HarishChandra.Parabolic
