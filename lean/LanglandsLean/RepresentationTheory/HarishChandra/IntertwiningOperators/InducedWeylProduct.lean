import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TransportLong
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardTransport
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts

/-! # The Weyl product and long image on the normalized inductions -/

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

include h hD
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 5300000 in
/-- Transfer to the actual normalized inductions over each chamber, with the value at
the identity fixed, gives the length-additive product and the Langlands quotient.

Blueprint: unitary_shimura.induced_weyl_product
-/
theorem induced_weyl_product (s t : RelativeChamber P₀ R ξ)
    (hs : s.val = ∅) (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hk : IsGreatest {W : Subrepresentation (joint ρ (σ s o)) | W ≠ ⊤} ((D s t).ker _ _))
    (hi : IsLeast {W : Subrepresentation (joint ρ (σ t o)) | W ≠ ⊥} ((D s t).range _ _))
    (hu : ∀ F : Hom ρ (σ s o) ρ (σ t o), ∃! c : ℂ, F = c • (D s t)) :
    let U := fun i ↦ induction (A i).r (ν o) τ (d o) P e.i (A i).j
    ∃ a : ∀ i, (joint ρ (σ i o)).Equiv (U i).obj.ρ,
      (∀ i v, compact_evaluation P e.i (A i).j (A i).r (ν o) τ (d o) (a i v) = q i v) ∧
      let T := fun i j ↦ transport (a i) (a j) 1 (D i j)
      (∀ i, T i i = IntertwiningMap.id _) ∧ (∀ i j : RelativeChamber P₀ R ξ,
        i.val ⊆ j.val → T i j ≠ 0) ∧
      (∀ i j r : RelativeChamber P₀ R ξ, i.val ⊆ j.val → j.val ⊆ r.val → T i r = (T j r).comp (T i j)) ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        T (F 0) (F n) = string T F n) ∧
      T s t ≠ 0 ∧
      (T s t).ker _ _ = (U s).radical ∧ (T s t).range _ _ = (U t).socle ∧
      ((T s t).range _ _).toRepresentation.IsIrreducible ∧
      (U s).head.obj.ρ.IsIrreducible ∧ (U t).socle.toRepresentation.IsIrreducible ∧
      (∃! α : Representation.Equiv (U s).head.obj.ρ (U t).socle.toRepresentation,
        ∀ v, (α ((GK.projection (X := U s) (U s).radical).hom.hom v)).val = T s t v) ∧
      (∀ F : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, ∃! c : ℂ, F = c • T s t) ∧
      ∀ {Z' : Type*} [AddCommGroup Z'] [Module ℂ Z']
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z'), π.IsIrreducible →
        ∀ f : IntertwiningMap (U s).obj.ρ π, Function.Surjective f →
          ∃! α : Representation.Equiv π ((T s t).range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T s t v := by
  intro U
  choose a ha using fun i ↦ (h i).equiv (A i).sum o
  let T := fun i j ↦ transport (a i) (a j) 1 (D i j)
  obtain ⟨h₁,hn,hp⟩ := hD.transfer a
  have ht : T s t ≠ 0 := hn s t (by rw [hs]; exact Finset.empty_subset _)
  obtain ⟨hK,hR,hH,hS,hf,hl,hq⟩ := GK.transport_long (U s) (U t) (a s) (a t)
    (D s t) hk hi hu (T s t) ht
  have hr : ((T s t).range _ _).toRepresentation.IsIrreducible := by rw [hR]; exact hS
  refine ⟨a,ha,h₁,hn,hp,?_,ht,hK,hR,hr,hH,hS,hf,hl,hq⟩
  intro n u v h₀ hev hℓ
  exact weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
    (Q := fun i ↦ weylChambers hξ (u i)) h₀ hev hℓ
    (fun i _ ↦ weylChambers_spec hξ _ (u i).property) T h₁ hp

end Langlands.RealCoveringGroups.StandardIntegral
