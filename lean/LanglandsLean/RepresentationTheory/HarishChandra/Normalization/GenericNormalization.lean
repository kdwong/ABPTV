import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.ChamberNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAlong
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularCocycle

/-! # Simultaneous normalizations in all variables -/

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
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : ∀ i, G.IsRational (ρ i))
  (ha : ∀ i, G.FiniteMultiplicities (ρ i))
  {x w : Ω}
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
  (C : I → Finset ι) (hC : Function.Injective C)
  (hx : ∀ i, ∃ y, (∀ t, α t y ≠ 0) ∧ (∀ t, t ∈ C i ↔ α t y < 0))
  (hy : ∀ y, (∀ t, α t y ≠ 0) → ∃ i, ∀ t, t ∈ C i ↔ α t y < 0)

local notation "R" => Algebra.adjoin ℂ (Set.range (fun l : Dual ℂ Ω ↦ (l : Ω → ℂ)))

include hα hp hG hr ha hC hx hy

set_option maxHeartbeats 1680000 in
/-- The regular specialization lines have representatives satisfying
all increasing triple identities simultaneously.

Blueprint: unitary_shimura.generic_normalization
-/
theorem generic_normalization (a b : I) (ha₀ : C a = ∅) (hb : C b = Finset.univ)
    (hstep : ∀ i j, C i ⊆ C j → (C j \ C i).card = 1 →
      ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularAlong w x (σ i) (σ j) T ∧
        Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _))
    (he : eigenforms (joint (ρ b) (σ b x)) N u χ ≠ ⊥)
    (hs : ∀ i, IsGenericAlong w {z | (joint (ρ i) (σ i z)).IsIrreducible}) :
    ∃ B : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x),
      (∀ i j, C i ⊆ C j → B i j ≠ 0 ∧ IsRegularAlong w x (σ i) (σ j) (B i j) ∧
        Set.InjOn (B i j).toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _) ∧
        ∀ U : Hom (ρ i) (σ i x) (ρ j) (σ j x), IsRegularAlong w x (σ i) (σ j) U →
          ∃! c : ℂ, U = c • B i j) ∧
      (∀ i, B i i = IntertwiningMap.id _) ∧
      (∀ i j k, C i ⊆ C j → C j ⊆ C k → B i k = (B j k).comp (B i j)) ∧
      ∃ (U : Set Ω) (F : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)),
        (∀ y, ∀ f ∈ R, (∀ z ∈ U, f z = 0) → f y = 0) ∧ IsRationalCocycle σ U F ∧
        ∀ i j, C i ⊆ C j → HasOperatorValue R U x (F i j) (Hom.group (B i j)) := by
  classical
  have : Finite I := Finite.of_injective _ hC
  let r := fun i j ↦ C i ⊆ C j ∧ (C j \ C i).card = 1
  have hg (i j) : ∃ S : Set Ω, IsGenericAlong w S ∧ (r i j →
      ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x),
        IsRegularSpecialization R S x (σ i) (σ j) T ∧
        Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _)) := by
    by_cases h : r i j
    · obtain ⟨T,⟨S,hS,ht⟩,hi⟩ := hstep i j h.1 h.2
      exact ⟨S,hS,fun _ ↦ ⟨T,ht,hi⟩⟩
    · exact ⟨Set.univ,fun _ ↦ by simp,fun h' ↦ (h h').elim⟩
  choose S hS ht using hg
  have hd := (IsGenericAlong.iInter hs).inter
    (IsGenericAlong.iInter fun i ↦ IsGenericAlong.iInter (hS i))
  obtain ⟨B,hB,hi,hm⟩ := chamber_normalization α hα p hp hG hr ha
    C hC hx hy a b ha₀ hb (fun i j hij hc ↦ by
      obtain ⟨T,hT,hi⟩ := ht i j ⟨hij,hc⟩
      exact ⟨T,hT.restrict (fun _ hz ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 i) j),hi⟩)
    he (hd.dense x) (fun i _ hz ↦ Set.mem_iInter.mp hz.1 i)
  have hp₀ (i) : C a ⊆ C i := by rw [ha₀]; exact Finset.empty_subset _
  have hc := IsRegularSpecialization.rational_cocycle (r := fun i j ↦ C i ⊆ C j) hG hr ha
    hd (fun i _ hz ↦ Set.mem_iInter.mp hz.1 i) B
    (fun i j hij ↦ ⟨(hB i j hij).1,(hB i j hij).2.1⟩) a hp₀
    (fun i j hij ↦ hm a i j (hp₀ i) hij)
  refine ⟨B,fun i j hij ↦ ?_,hi,hm,hc⟩
  obtain ⟨hn,h₁,h₂,_⟩ := hB i j hij
  have h₃ : IsRegularAlong w x (σ i) (σ j) (B i j) := ⟨_,hd,h₁⟩
  refine ⟨hn,h₃,h₂,fun U hu ↦ ?_⟩
  obtain ⟨c,hc⟩ := hu.proportional hG (hr i) (ha i) (hs i) (hs j) h₃ hn
  exact ⟨c,hc,fun _ hu ↦ smul_left_injective ℂ hn (hu.symm.trans hc)⟩

end Langlands.RealCoveringGroups.StandardIntegral
