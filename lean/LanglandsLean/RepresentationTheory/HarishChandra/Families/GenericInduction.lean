import LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.LeviLimit
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactLimit
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableInduction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.EvaluationSurjective

/-! # Generic irreducibility of normalized induction from the compact orbit -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g) (η : Module.Dual ℂ g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ η} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  (hp : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)) (hk : ∀ Z, η (P.embedding Z) = 0)

include h hν hp hk

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An algebraic criterion for generic simplicity for any irreducible
admissible inducing module. Only the scalar orbit is tested.

Blueprint: harish_chandra.generic_induction
-/
theorem IsCompactFamily.generic_induction_of_countable (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hs₀ : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)}) :
    {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable := by
  have := P.finite
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ l))) (joint τ d).asModule
  have hon : Function.Surjective q := by
    intro y
    obtain ⟨f,hf,he⟩ := section_at_identity e.i hτ.1 e.pull e.point e.closed Q.reductive y
    obtain ⟨v,hv⟩ := h.full f hf
    exact ⟨v, by simpa only [map_one,Module.End.one_apply] using (hv 1).trans he⟩
  have : Nontrivial V := hon.nontrivial
  have hi := regular_restriction e.i e.pull e.point
  have had := admissible_of_evaluation (L := P.group) e.i hi Q.reductive ha
    q.toLinearMap (q.isIntertwining _ _) h.separates
  let π := fun z ↦ joint ρ (σ z)
  have hK (z k) : ∃ m, ρ k = π z m := ⟨FreeMonoid.of (.inl k),rfl⟩
  refine operatorsAtInfinity.generic_simple P.reductive (h.compatible 0).1 had π hK
    hs₀ (irreducible_at_infinity (h.compatible 0).1 Q.reductive hi
      q h.separates d π hK ?_ (fun Y ↦ h.levi_limit hν hp hk Y (hl Y)))
  intro f hf hf'
  obtain ⟨U,B,hU⟩ := IsSymbolLift.adjoin (h.symbol_lift hν hp hk) (hm f hf hf')
  refine ⟨_,hU.stable,fun k v ↦ ?_⟩
  simp only [zero_smul,add_zero]
  exact hU.value k v

/-- Irreducibility of the inducing module gives countable dimension
of the regular compact sections.

Blueprint: harish_chandra.generic_induction
-/
theorem IsCompactFamily.generic_induction (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)}) :
    {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable := by
  exact h.generic_induction_of_countable hν hp hk hτ ha (h.countable hτ 0) hm hl

end Langlands.HarishChandra.Parabolic
