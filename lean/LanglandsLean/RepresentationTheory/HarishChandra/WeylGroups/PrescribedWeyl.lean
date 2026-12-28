import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeTransport
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallFactor
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts

/-! # Coherent relative Weyl factorizations with prescribed long value -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l : Type*}
  [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {o w : Ω}

variable {ι₀ X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsCrystallographic] [P₀.IsReduced]
  {b : P₀.Base} {R : Set ι₀} {ξ : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u₀

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {q : IntertwiningMap (ρ.comp e.i) τ}
  {σ : RelativeChamber P₀ R ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {D : ∀ i j, Hom ρ (σ i o) ρ (σ j o)}

include hτ

set_option maxHeartbeats 5200000 in
/-- The same system of induced regular values gives every length-additive expression.

Blueprint: unitary_shimura.prescribed_weyl
-/
theorem prescribed_weyl (had : Q.group.FiniteMultiplicities τ) (hs : s.val = ∅)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) q)
    (hD : IsStandardSystem ρ σ (fun i ↦ i.val) w o D)
    (hu : ∀ B : Hom ρ (σ s o) ρ (σ t o), ∃! c : ℂ, B = c • D s t)
    (hg : ∀ i, IsFinitelyGeneratedLieAction (σ i o))
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω) (hw : ∀ j, α j w = 1)
    (hst : ∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
      Nonempty (WallStage.{u₀} (A i) (A j) ν (α k)))
    {U : RelativeChamber P₀ R ξ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    {δ : ∀ i, Representation ℂ (FreeMonoid (K ⊕ g)) (U i)}
    (a : ∀ i, (joint ρ (σ i o)).Equiv (δ i))
    (T : IntertwiningMap (δ s) (δ t)) (hn : T ≠ 0)
    (hz : s = t → ∀ v, T (a s v) = a t v) :
    ∃ F : ∀ i j, Hom ρ (σ i o) ρ (σ j o),
      IsStandardSystem ρ σ (fun i ↦ i.val) w o F ∧
      (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
        ∃ B : WallStage.{u₀} (A i) (A j) ν (α k),
          B.Induces d (σ i) (σ j) q q o (F i j)) ∧
      let B := fun i j ↦ transport (a i) (a j) 1 (F i j)
      B s t = T ∧ (∀ i, B i i = IntertwiningMap.id _) ∧
      (∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val → B i j ≠ 0) ∧
      (∀ i j k : RelativeChamber P₀ R ξ, i.val ⊆ j.val → j.val ⊆ k.val →
        B i k = (B j k).comp (B i j)) ∧
      ∀ (n : ℕ) (u v : ℕ → P₀.weylGroup) (L : ℕ → RelativeChamber P₀ R ξ),
        u 0 = 1 → (∀ i < n, u (i+1) = v i * u i) →
        (inversions P₀ b (u n)).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        (∀ i ≤ n, IsWeylChamber P₀ R ξ b (u i) (L i)) →
        B (L 0) (L n) = string B L n := by
  have hi (i : RelativeChamber P₀ R ξ) : s.val ⊆ i.val := by rw [hs]; exact Finset.empty_subset _
  obtain ⟨F,hF,he,h₁,h₂,h₃⟩ := hD.prescribe_transport s t hi hu a T hn hz
  refine ⟨F,hF,?_,he,h₁,h₂,h₃,?_⟩
  · intro i j k hij heq
    obtain ⟨B⟩ := hst i j k hij heq
    exact ⟨B,B.factor (α := α) (i := k) hw hτ had (h i) (h j) (hg i)
      (hF.regular i j hij).2.2⟩
  intro n u v L h₀ hm hl hL
  exact weyl_product (w := u) (v := v) (n := n) (Q := L) h₀ hm hl hL
    (fun i j ↦ transport (a i) (a j) 1 (F i j)) h₁ h₃

end Langlands.RealCoveringGroups.StandardIntegral
