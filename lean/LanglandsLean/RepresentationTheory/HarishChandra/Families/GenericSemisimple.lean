import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericInduction
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingCoordinates

/-! # Generic irreducibility for a semisimple direction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  [HasCentralRadical ℂ g] (a : g)

include h hν

/-- A closed compact orbit in the indicated direction suffices.
The quadratic condition on the Levi has been discharged.

Blueprint: harish_chandra.generic_semisimple
-/
theorem IsCompactFamily.generic_semisimple (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hs : (ad ℂ g a).IsSemisimple)
    (hc : ∀ Y, ⁅a,e.b Y⁆ = 0)
    (hp : ∀ Y, killingForm ℂ g a (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y))
    (hk : ∀ Z, killingForm ℂ g a (P.embedding Z) = 0)
    (hm : ∀ f, P.group.Regular f → (∀ b k, f (e.i b * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P (killingForm ℂ g a)))) :
    {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable := by
  have := P.finite
  exact h.generic_induction hν hp hk hτ ha hm fun Y ↦ killing_quadratic P a hs _ (hc Y)

end Langlands.HarishChandra.Parabolic
