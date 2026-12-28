import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSpace
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompactOrdinary
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicProduct

/-! # Admissible Weyl products and the irreducible Langlands quotient -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {H K l g E : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {a : l} {o w : Ω}

variable {ι₀ X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ : X} {x : X →ₗ[ℝ] ℝ}
variable
  {V : RelativeChamber P₀ R ξ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ Module.End ℂ (V i)}

  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  {q : ∀ i, IntertwiningMap ((ρ i).comp e.i) τ}
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d) {ω : ℂ}

set_option quotPrecheck false
local notation "I" => (Parabolic.induction (A s).r (ν o) τ d P e.i (A s).j)
local notation "D₊" => (Parabolic.induction (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A s).j)
local notation "ε" => (compact_evaluation P e.i (A s).j (A s).r (dualCharacter (ν o)) (dual τ) (dualLie hτ))
local notation "χ" => (halfTrace (A s).r ((A s).t a) - (ν o) a - ω)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "D₋" => (Parabolic.induction (A t).r (dualCharacter (ν o)) (dual τ) (dualLie hτ) P e.i (A t).j)
local notation "D₂" =>
  (Parabolic.induction (A t).r (dualCharacter (dualCharacter (ν o))) (dual (dual τ))
    (dualLie (contragredient hτ)) P e.i (A t).j)
local notation "ε₂" =>
  (compact_evaluation P e.i (A t).j (A t).r (dualCharacter (dualCharacter (ν o)))
    (dual (dual τ)) (dualLie (contragredient hτ)))
local notation "χ₂" => (halfTrace (A t).r ((A t).t (-a)) - dualCharacter (ν o) (-a) - ω)


local notation "χ₀" => (ν o (-a) + halfTrace (A t).r ((A t).t (-a)) + -ω)

set_option maxHeartbeats 6600000 in
/-- The ordinary exponent criterion gives the irreducible image of the long
operator. The same choice factors for every admissible length-additive
Weyl product, with the intermediate inducing realizations indexed by chambers.

Blueprint: unitary_shimura.standard_weyl
-/
theorem standard_weyl
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ h Z, ν o (Q.adjoint h Z) = ν o Z) (hν₀ : ∀ U, ν o (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ) (hω : ∀ x, d a x = ω • x)
    (hb : ExcludesRay ((D₊).differential (e.b a)) ((D₊).differential '' (A s).positiveDirections a)
      χ (LinearMap.ker (ε).toLinearMap))
    (he₁ : OppositeExponents (I).compatible ((A t).positiveDirections (-a))
      ((A s).positiveDirections a) (e.b a) χ)
    (hb₂ : ExcludesRay ((D₂).differential (e.b (-a)))
      ((D₂).differential '' (A t).positiveDirections (-a)) χ₂ (LinearMap.ker (ε₂).toLinearMap))
    (he₂ : OppositeExponents (D₋).compatible ((A s).positiveDirections (- -a))
      ((A t).positiveDirections (-a)) (e.b (-a)) χ₂)
    {r : Type*} [LieRing r] [LieAlgebra ℂ r] (i₀ : r →ₗ⁅ℂ⁆ p t)
    (hz : power (Set.range ((action (A t).r (ν o) d).comp i₀)) 1 ≠ ⊤)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hd : ∀ i, b.IsPos i → 0 ≤ x (P₀.root i))
    (hd' : ∀ i ∈ b.support, i ∉ R → 0 < x (P₀.root i))
    (hs₀ : s.val = ∅) (ht : t.val = Finset.univ)
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r ν (fun _ ↦ d) (σ i) (q i))
    (hst : ∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val → (j.val \ i.val).card = 1 →
      Nonempty (AdjacentStages P Q τ d b R ξ x (ρ i) (σ i) (ρ j) (σ j) o w
        (Set.range fun X ↦ FreeMonoid.of (.inr ((A t).j (i₀ X))))
        (FreeMonoid.of (.inr (e.b (-a)))) χ₀)) :
    ∃ D : ∀ i j, Hom (ρ i) (σ i o) (ρ j) (σ j o),
      (∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val → D i j ≠ 0 ∧ IsRegularAlong w o (σ i) (σ j) (D i j) ∧
        ∀ U : Hom (ρ i) (σ i o) (ρ j) (σ j o), IsRegularAlong w o (σ i) (σ j) U →
          ∃! c : ℂ, U = c • D i j) ∧
      (∀ i, D i i = IntertwiningMap.id _) ∧
      (∀ i j k : RelativeChamber P₀ R ξ, i.val ⊆ j.val → j.val ⊆ k.val → D i k = (D j k).comp (D i j)) ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        D (F 0) (F n) = string D F n) ∧
      (∃ (S : Set Ω) (F : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)),
        (∀ y, ∀ f ∈ Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ)),
          (∀ z ∈ S, f z = 0) → f y = 0) ∧ IsRationalCocycle σ S F ∧
        ∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val →
          HasOperatorValue (Algebra.adjoin ℂ (Set.range fun b : Module.Dual ℂ Ω ↦ (b : Ω → ℂ)))
            S o (F i j) (Hom.group (D i j))) ∧
      let T := D s t
      IsGreatest {S : Subrepresentation (joint (ρ s) (σ s o)) | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation (joint (ρ t) (σ t o)) | S ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : Hom (ρ s) (σ s o) (ρ t) (σ t o), ∃! z : ℂ, U = z • T) ∧
      IsHarishChandraModule P (ρ s) (σ s o) ∧
      harishChandra P (GK.submodule (X := ofActions ((h t).compatible o)) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint (ρ s) (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  have hw (v : E) : d (-a) v = (-ω) • v := by rw [map_neg,LinearMap.neg_apply,hω,neg_smul]
  have he := (A t).evaluation_eigenform (ν o) hτ hν hν₀ hw i₀ hz
  obtain ⟨β,_⟩ := (h t).equiv (A t).sum o
  have he' := eigenforms_of_injection β.toIntertwiningMap
    (pullback_of_surjective _ β.surjective) he
  have hy₀ : ξ ∈ leviSpace P₀ R := (mem_leviSpace _ _ _).mpr hξ.2.1
  obtain ⟨D,hD,hi,hm,_,_,hc⟩ := standard_space hτ had hξ hd hd'
    (fun i : ↥(relativeWalls P₀ R ξ) ↦ i.val) Subtype.val_injective
    ⟨ξ,hy₀⟩ (relative_wall_one P₀ R ξ hy₀) (fun i : RelativeChamber P₀ R ξ ↦ i.val)
    Subtype.val_injective SignChamber.exists_point SignChamber.of_regular
    s t hs₀ ht A ho hl haff hop h hst he'
  have hn := (hD s t (by rw [hs₀]; exact Finset.empty_subset _)).1
  exact ⟨D,hD,hi,hm,(fun n u v h₀ hu hℓ ↦
      weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
        (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
        (fun i _ ↦ weylChambers_spec hξ _ (u i).property) D hi hm),hc,
    compact_ordinary (A s) (A t) hτ ho hν hν₀ had hω hb he₁ hb₂ he₂ (h s) (h t) (D s t) hn⟩

end Langlands.RealCoveringGroups.StandardIntegral
