import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalPairings
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperExponents
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SubmoduleEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity

/-! # Vanishing on proper submodules by minimal exponents -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet PairInduction
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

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
  {a : l} {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)
local notation "D₊" => (induction A.r (dualCharacter ν) (dual τ) (dualLie hτ) P e.i A.j)
local notation "X₊" => (joint (I).compact (I).differential)
local notation "ε" => (compact_evaluation P e.i A.j A.r (dualCharacter ν) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace A.r (A.t a) - ν a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


local notation "U₀" => (joint (dual τ) (action A.r (dualCharacter ν) (dualLie hτ)))
local notation "Xdual" => (joint (dual (I).compact) (dualLie (I).compatible))

set_option maxHeartbeats 3200000 in
/-- The eigenforms of the minimal nilradicals suffice for
vanishing on every proper submodule. No finiteness property of
ordinary restriction for the larger parabolic is used.

Blueprint: harish_chandra.leading_vanishing
-/
theorem leading_vanishing (ho : Opposite A B a)
    (hν : ∀ h Z, ν (Q.adjoint h Z) = ν Z) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (M : Set l) (N : Set g) (hM : ∀ Y ∈ M, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (hz : power (d '' M) 1 ≠ ⊤)
    (hb : IsLeadingQuotient ((D₊).differential (e.b a)) ((D₊).differential '' N)
      χ (LinearMap.ker (ε).toLinearMap))
    (he : OppositeExponents (I).compatible (B.positiveDirections (-a) ∪ e.b '' M) N (e.b a) χ)
    (C : Subrepresentation X₊) (hc : C ≠ ⊤)
    (U : IntertwiningMap C.toRepresentation (O).obj.ρ) : U = 0 := by
  obtain ⟨c⟩ := A.dual_equiv ν hτ hν hν₀ had
  obtain ⟨δ,heq,hs⟩ := dual_morphism P (inclusion e.i A.j) U₀ c
  have hδ (f) : δ f = ε (c.symm f) := heq f
  have ht (X : g) (v : (D₊).obj) :
      c.toLinearMap ((D₊).differential X v) = dualLie (I).compatible X (c.toLinearMap v) :=
    c.isIntertwining _ _ (FreeMonoid.of (.inr X)) v
  have hb' : IsLeadingQuotient (dualLie (I).compatible (e.b a))
      (dualLie (I).compatible '' N) χ (LinearMap.ker δ.toLinearMap) :=
    hb.map ht (fun f hf ↦ ⟨c.symm f,(hδ f).symm.trans hf,c.apply_symm_apply f⟩)
  have := dual_irreducible hτ had
  have := irreducible A.r (dualCharacter ν) (dual τ) (dualLie hτ) (fun x ↦ ⟨_,A.rt x⟩)
  by_contra hu
  have hw (v : E) : d (-a) v = (-ω) • v := by rw [map_neg,LinearMap.neg_apply,hω,neg_smul]
  have hn := B.minimal_eigenform ν hw M hM hz U hu
  have hχ : ν (-a) + halfTrace B.r (B.t (-a)) + -ω = χ := by
    rw [map_neg,map_neg,map_neg,ho.trace_eq]
    abel
  rw [hχ,map_neg] at hn
  obtain ⟨t,ht,f,hf,hu',hn',ha⟩ := he C hn
  apply hf
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨w,hw',hw⟩ := annihilator_evaluation (I).compatible δ hs C hc (δ v)
  have h := hb' t ht f hn' ha (v-w)
    (LinearMap.mem_ker.mpr (show δ (v-w) = 0 from by rw [map_sub,hw,sub_self]))
  rwa [map_sub,hu' w hw',sub_zero] at h

end Langlands.HarishChandra.Parabolic
