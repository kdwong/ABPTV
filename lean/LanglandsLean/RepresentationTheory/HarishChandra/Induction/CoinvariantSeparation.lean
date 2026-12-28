import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NormalizerSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting

/-! # Finite-dimensional evaluation along the inducing minimal nilradical -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

open Jacquet
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u p : Type*}
  [Group H] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] [LieRing p] [LieAlgebra ℂ p]
  [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  (A : Splitting e p) (ν : LieCharacter ℂ l) (hτ : IsGKModule Q τ d)
  {i : u →ₗ⁅ℂ⁆ l} {a : Submodule ℂ l} {H₀ : l} {B : Finset l}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "ε" => (compact_evaluation P e.i A.j A.r ν τ d)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include hτ in
set_option maxHeartbeats 1450000 in
/-- The map obtained from evaluation by passing to ordinary minimal Levi
coinvariants has finite target, separates by compact translates, and
has kernel stable under the inverse image of the normalizer.

Blueprint: harish_chandra.coinvariant_separation
-/
theorem Splitting.coinvariant_separation
    (had : Q.group.FiniteMultiplicities τ)
    (hI : Osborne.IsIwasawa Q i a H₀ B) (hn : ∀ X ∈ a, X ∈ i.range.normalizer) :
    let L := power (Set.range (d.comp i)) 1
    let q := L.mkQ.comp (ε).toLinearMap
    Module.Finite ℂ (E ⧸ L) ∧ (∀ v, (∀ k, q ((I).compact k v) = 0) → v = 0) ∧
      ∀ Y, A.r Y ∈ i.range.normalizer → ∀ v, q v = 0 →
        q ((I).differential (A.j Y) v) = 0 := by
  let L := power (Set.range (d.comp i)) 1
  obtain ⟨hf,hs⟩ := hI.first_separation hn hτ had
  refine ⟨hf,?_,?_⟩
  · intro v hv
    refine compact_evaluation_separates P e.i A.j A.r ν τ d A.sum v fun k ↦ hs _ fun m ↦ ?_
    have hh := hv (e.i m * k)
    rw [map_mul, Module.End.mul_apply] at hh
    have he := (ε).isIntertwining _ _ m ((I).compact k v)
    rw [← he]
    exact (Submodule.Quotient.mk_eq_zero _).mp hh
  intro Y hY v hv
  have hv' : ε v ∈ L := (Submodule.Quotient.mk_eq_zero _).mp hv
  change L.mkQ (ε ((I).differential (A.j Y) v)) = 0
  rw [compact_evaluation_lie]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact L.add_mem (Osborne.normalizer_stable d hY hv')
    (L.smul_mem (ν (A.r Y) + halfTrace A.r Y) hv')

end Langlands.HarishChandra.Parabolic
