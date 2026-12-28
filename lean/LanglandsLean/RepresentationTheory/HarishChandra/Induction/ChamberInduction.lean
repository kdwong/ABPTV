import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalPairings
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberWeights
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGrading
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalChamberWalls

/-! # Leading forms for one orientation of a Cartan chamber -/

noncomputable section

open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ v κ γ ε

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J]
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}


variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}
  {E : Type v} [AddCommGroup E] [Module ℂ E]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  (C : CartanChamber.{w₀} b J A a i N)
  [(joint τ d).IsIrreducible]

attribute [local instance] PairInduction.additive CompactInduction.additive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

include C

omit [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  [Fintype J] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie] in
set_option maxHeartbeats 900000 in
/-- Nonvanishing of the ordinary quotient inside the inducing Levi.

Blueprint: unitary_shimura.chamber_induction
-/
theorem CartanChamber.ordinary_nonzero (hτ : IsGKModule Q τ d)
    (ha : Q.group.FiniteMultiplicities τ) :
    power (d '' N) 1 ≠ ⊤ := by
  have hmap := congrArg (Submodule.map d.toLinearMap) C.hi₁
  rw [Submodule.map_span,Submodule.map_span,← Set.range_comp] at hmap
  have hpow : power (Set.range (d.comp C.i₁)) = power (d '' N) := power_eq_of_span hmap
  rw [← hpow]
  obtain ⟨_,hs⟩ := C.hJ.first_separation C.hn₁ hτ ha
  intro heq
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ l))) (joint τ d).asModule
  obtain ⟨y,hy⟩ := exists_ne (0 : E)
  exact hy (hs y fun k ↦ heq.symm ▸ Submodule.mem_top)

omit [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  [Fintype J] [Module.Finite ℂ u] [LieModule.IsNilpotent u u] in
set_option maxHeartbeats 1300000 in
/-- Finite generation and admissibility for every twist.

Blueprint: unitary_shimura.chamber_induction
-/
theorem CartanChamber.induced (hτ : IsGKModule Q τ d) (ha : Q.group.FiniteMultiplicities τ)
    (ν : LieCharacter ℂ l) (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0) :
    IsHarishChandraModule P (induction A.r ν τ d P e.i A.j).compact
      (induction A.r ν τ d P e.i A.j).differential :=
  A.real_harish_chandra_induction ν hτ C.compact hν hν₀ ha C.hJ C.hn₁ C.orthogonal C.hadapt C.hX

set_option maxHeartbeats 3500000 in
/-- The two conclusions of the ordinary tempered criterion in this orientation.

Blueprint: unitary_shimura.chamber_induction
-/
theorem CartanChamber.negative {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'}
    (ho : Opposite A B a) {ψ : ℂ → LieCharacter ℂ l} (L : IsGradingLine e a ψ)
    (hτ : IsGKModule Q τ d) (ha : Q.group.FiniteMultiplicities τ)
    (ν : LieCharacter ℂ l) (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    {ω : ℂ} (hω : ∀ v, d a v = ω • v)
    {ξ ρM : X} (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hd : ∀ y : Dual ℝ X, (ν (C.H₀ (y,0)) + halfTrace A.r (A.t (C.H₀ (y,0))) -
      C.r (y,0)).re = -y ξ - y ρM)
    (ht : HasTemperedExponents R J ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N)) :
    IsMonoform (induction A.r ν τ d P e.i A.j).obj.ρ ∧
    IsLeadingQuotient ((induction A.r ν τ d P e.i A.j).differential (e.b a))
      ((induction A.r ν τ d P e.i A.j).differential '' (A.positiveDirections a ∪ e.b '' N))
      (ν a + halfTrace A.r (A.t a) + ω)
      (LinearMap.ker (compact_evaluation P e.i A.j A.r ν τ d).toLinearMap) := by
  have := P.finite
  have hg (μ : LieCharacter ℂ l) (h₁ : ∀ k X, μ (Q.adjoint k X) = μ X)
      (h₂ : ∀ U, μ (Q.embedding U) = 0) :=
    (C.hI.good (C.induced hτ ha μ h₁ h₂)).finite
  obtain ⟨ζ,⟨hζ,hη⟩,_⟩ := C.grading
  obtain ⟨n,T,α,hT,hα,hx'⟩ := C.weights ho.central
  have hn := C.ordinary_nonzero hτ ha
  have hp := power_span d C.levi_span
  unfold HasTemperedExponents at ht
  rw [← hp] at hn ht
  obtain ⟨hm,hq⟩ := cartan_leading C.levi_generators C.generators_span ho L ν hν hν₀ hτ ha
    C.hI C.hH hg hω C.H₀ C.h₀ C.hb C.hx hξ hζ hη hd ht C.minimal_walls hn C.hZ C.hr
    C.ht₀ C.hn₀ C.hj C.central_action T α hT hα hx' C.coroots
  refine ⟨hm,?_⟩
  unfold IsLeadingQuotient at hq ⊢
  rwa [power_span _ (C.hi.symm.trans C.generators_span)]

end Langlands.RealCoveringGroups.StandardIntegral
