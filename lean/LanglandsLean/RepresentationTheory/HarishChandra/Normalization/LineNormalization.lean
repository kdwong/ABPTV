import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.ChamberNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue

/-! # Simultaneous normalizations on a single line -/

noncomputable section

open Module Relation Representation

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℝ A]
  (α : ι → Module.Dual ℝ A) (hα : Function.Injective α) (p : A) (hp : ∀ t, α t p = 1)

variable {I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, ℂ → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : ∀ i, G.IsRational (ρ i))
  (ha : ∀ i, G.FiniteMultiplicities (ρ i))
  {x : ℂ}
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
  (C : I → Finset ι) (hC : Function.Injective C)
  (hx : ∀ i, ∃ y, (∀ t, α t y ≠ 0) ∧ (∀ t, t ∈ C i ↔ α t y < 0))
  (hy : ∀ y, (∀ t, α t y ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ α t y < 0)

include hα hp hG hr ha hC hx hy

set_option maxHeartbeats 1680000 in
/-- The regular specialization lines have representatives satisfying
all increasing triple identities simultaneously.

Blueprint: unitary_shimura.line_normalization
-/
theorem line_normalization (a b : I) (ha₀ : C a = ∅) (hb : C b = Finset.univ)
    (hstep : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsLineSpecialization x (σ i) (σ j) T ∧
        Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _))
    (he : eigenforms (joint (ρ b) (σ b x)) N u χ ≠ ⊥)
    (hs : ∀ i, {z | ¬(joint (ρ i) (σ i z)).IsIrreducible}.Countable) :
    ∃ B : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x),
      (∀ i j, C i ⊆ C j → B i j ≠ 0 ∧ IsLineSpecialization x (σ i) (σ j) (B i j) ∧
        Set.InjOn (B i j).toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _) ∧
        ∀ U : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsLineSpecialization x (σ i) (σ j) U →
          ∃! c : ℂ, U = c • B i j) ∧
      (∀ i, B i i = IntertwiningMap.id _) ∧
      ∀ i j k, C i ⊆ C j → C j ⊆ C k → B i k = (B j k).comp (B i j) := by
  classical
  have : Finite I := Finite.of_injective _ hC
  let R := Algebra.adjoin ℂ (Set.range (fun c : Dual ℂ ℂ ↦ (c : ℂ → ℂ)))
  let r := fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1
  have hg (i j) : ∃ S : Set ℂ, S.Countable ∧ (r i j →
      ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x),
        IsRegularSpecialization R Sᶜ x (σ i) (σ j) T ∧
        Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _)) := by
    by_cases h : r i j
    · obtain ⟨T,⟨S,hS,ht⟩,hi⟩ := hstep i j h.1 h.2
      exact ⟨S,hS,fun _ ↦ ⟨T,ht,hi⟩⟩
    · exact ⟨∅,Set.countable_empty,fun h' ↦ (h h').elim⟩
  choose S hS ht using hg
  have hd := (Set.countable_iUnion hs).union
    (Set.countable_iUnion fun i ↦ Set.countable_iUnion (hS i))
  have hh := zero_on_infinite_line (complement_infinite hd) x
  obtain ⟨B,hB,hi,hm⟩ := chamber_normalization α hα p hp hG hr ha
    C hC hx hy a b ha₀ hb (fun i j hij hc ↦ by
      obtain ⟨T,hT,hi⟩ := ht i j ⟨hij,hc⟩
      exact ⟨T,hT.restrict (fun _ hz h ↦ hz (.inr (Set.mem_iUnion.mpr
        ⟨i,Set.mem_iUnion.mpr ⟨j,h⟩⟩))),hi⟩) he hh
    (fun i _ hz ↦ Classical.byContradiction fun h ↦ hz (.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))
  refine ⟨B,fun i j hij ↦ ?_,hi,hm⟩
  obtain ⟨hn,h₁,h₂,_⟩ := hB i j hij
  have h₃ : IsLineSpecialization x (σ i) (σ j) (B i j) := ⟨_,hd,h₁⟩
  refine ⟨hn,h₃,h₂,fun U hu ↦ ?_⟩
  obtain ⟨c,hc⟩ := hu.proportional hG (hr i) (ha i) (hs i) (hs j) h₃ hn
  exact ⟨c,hc,fun _ hu ↦ smul_left_injective ℂ hn (hu.symm.trans hc)⟩

end Langlands.RealCoveringGroups.StandardIntegral
