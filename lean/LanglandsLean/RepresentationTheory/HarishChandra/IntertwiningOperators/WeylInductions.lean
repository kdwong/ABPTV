import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardTransport
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts

/-! # Weyl products on the conjugated normalized inductions -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {Ω V E : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {ν : Ω → LieCharacter ℂ l} {d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {o w : Ω}

variable {ι : Type*} {X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι} {ξ : X}
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (A : ∀ i, Splitting e (p i))
  {σ : RelativeChamber P₀ R ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {q : RelativeChamber P₀ R ξ → IntertwiningMap (ρ.comp e.i) τ}
  (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν d (σ i) (q i))
  {D : ∀ i j, Hom ρ (σ i o) ρ (σ j o)}
  (hD : IsStandardSystem ρ σ (fun i ↦ i.val) w o D)
  (k : RelativeChamber P₀ R ξ → K)

include h hD
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2600000 in
/-- The Weyl product in normalized inductions with conjugated Levi embeddings.

Blueprint: unitary_shimura.weyl_inductions
-/
theorem weyl_inductions (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ)) :
    let U := fun i ↦ induction (A i).r (ν o) τ (d o) P ((PairEmbedding.inner P (k i)).comp e).i
      ((A i).conjugate (k i)).j
    ∃ a : ∀ i, (joint ρ (σ i o)).Equiv (U i).obj.ρ,
      (∀ i v, compact_evaluation P ((PairEmbedding.inner P (k i)).comp e).i
        ((A i).conjugate (k i)).j (A i).r (ν o) τ (d o) (a i v) = q i (ρ (k i)⁻¹ v)) ∧
      let T := fun i j ↦ transport (a i) (a j) 1 (D i j)
      (∀ i, T i i = IntertwiningMap.id _) ∧ (∀ i j : RelativeChamber P₀ R ξ,
        i.val ⊆ j.val → T i j ≠ 0) ∧
      (∀ i j r : RelativeChamber P₀ R ξ, i.val ⊆ j.val → j.val ⊆ r.val → T i r = (T j r).comp (T i j)) ∧
      ∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        T (F 0) (F n) = string T F n := by
  choose a ha using fun i ↦ ((h i).conjugate_equiv (k i) o).exists
  obtain ⟨hi,hn,hp⟩ := hD.transfer a
  refine ⟨a,ha,hi,hn,hp,fun n u v h₀ hu hℓ ↦ ?_⟩
  exact weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
    (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
    (fun i _ ↦ weylChambers_spec hξ _ (u i).property)
    (fun i j ↦ transport (a i) (a j) 1 (D i j)) hi hp

end Langlands.RealCoveringGroups.StandardIntegral
