import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalOpposite
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalGeneric
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableSpan
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.EvaluationSurjective

/-! # Nonzero opposite intertwiners at generic parameters -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {B : Splitting e p'}
  {ν : ℂ → LieCharacter ℂ l} {η : Dual ℂ g}

  {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {q : Representation.IntertwiningMap (ρ.comp e.i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {a : l}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (h' : IsCompactFamily P B.j B.r ν (fun _ ↦ d) δ q)
  (hν : ∀ Y, ∃ b : Dual ℂ ℂ, ∀ t, ν t Y - ν 0 Y = b t)

include h hν

/-- The infinitesimal action on the common compact space is affine on the line.

Blueprint: harish_chandra.generic_opposite
-/
theorem IsCompactFamily.affine_line (t : ℂ) (X : g) (v : V) :
    σ t X v = σ 0 X v + t • (σ 1 X - σ 0 X) v := by
  obtain ⟨L,hL⟩ := affine_induction A.j A.r ν d σ h.compatible A.sum
    q.toLinearMap h.separates h.parabolic hν X v
  rw [← sub_eq_iff_eq_add',LinearMap.sub_apply,hL,hL,← map_smul,smul_eq_mul,mul_one]

include h'

set_option maxHeartbeats 1400000 in
/-- Nonzero opposite morphisms on a co-countable subset of the line.
The argument uses neither a dualizing automorphism nor a comparison
between Jacquet modules.

Blueprint: harish_chandra.generic_opposite
-/
theorem IsCompactFamily.generic_opposite_of_countable [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    [Nontrivial E] (ho : Opposite A B a) (hη : IsRegularDirection A B ν η)
    (hτ : IsGKModule Q τ d) (ha : Q.group.FiniteMultiplicities τ)
    (hs₀ : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ t ∉ S, ∃ T : Hom ρ (σ t) ρ (δ t), T ≠ 0 := by
  have := P.finite
  have hs : Function.Surjective q := by
    intro w
    obtain ⟨f,hf,he⟩ := section_at_identity e.i hτ.1 e.pull e.point e.closed Q.reductive w
    obtain ⟨v,hv⟩ := h.full f hf
    exact ⟨v,by simpa only [map_one,End.one_apply] using (hv 1).trans he⟩
  have : Nontrivial V := hs.nontrivial
  have hi := regular_restriction e.i e.pull e.point
  have had := admissible_of_evaluation (L := P.group) e.i hi Q.reductive ha
    q.toLinearMap (q.isIntertwining _ _) h.separates
  obtain ⟨s,hc,ht⟩ := hs₀
  obtain ⟨T,h₀,hT⟩ := h.formal_opposite hη ho h' (δ := δ)
  refine Formal.generic_morphism P.reductive (h.compatible 0).1 had hc ht
    (h.affine_line hν) (h'.affine_line hν) hT ?_
  rw [h₀]
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact fun hz ↦ hv (DFunLike.congr_fun hz v)

/-- Finite generation at a single parameter gives the countable
spanning set used in the general assertion.

Blueprint: harish_chandra.generic_opposite
-/
theorem IsCompactFamily.generic_opposite [HasCentralRadical ℂ g] [HasCentralRadical ℂ l]
    [Nontrivial E] (ho : Opposite A B a) (hη : IsRegularDirection A B ν η)
    (hτ : IsGKModule Q τ d) (ha : Q.group.FiniteMultiplicities τ)
    {x : ℂ} (hg : IsFinitelyGeneratedLieAction (σ x)) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ t ∉ S, ∃ T : Hom ρ (σ t) ρ (δ t), T ≠ 0 := by
  have := P.finite
  exact h.generic_opposite_of_countable h' hν ho hη hτ ha (countable_span hg)

end Langlands.HarishChandra.Parabolic
