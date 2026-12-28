import LanglandsLean.RepresentationTheory.HarishChandra.Families.SimultaneousParameters
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorCancellation
import LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalTransition

/-! # Rational normalization on all pairs, regular on increasing intervals -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {r : I → I → Prop} {x : Ω}

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ Ω ↦ (a : Ω → ℂ)))

/-- On the indicated set all compact morphisms are simultaneous
intertwiners and satisfy every composition law. The coefficients
are rational after clearing polynomial denominators.

Blueprint: harish_chandra.rational_cocycle
-/
structure IsRationalCocycle (σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i))
    (S : Set Ω) (A : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j)) : Prop where
  rational : ∀ i j v (f : Dual ℂ (V j)), ∃ y ∈ S,
    (fun z ↦ f (A i j z v)) ∈ regularAtPoint R S y
  lie : ∀ i j, ∀ z ∈ S, ∀ X v, A i j z (σ i z X v) = σ j z X (A i j z v)
  identity : ∀ i, ∀ z ∈ S, A i i z = IntertwiningMap.id _
  comp : ∀ i j k, ∀ z ∈ S, A i k z = (A j k z).comp (A i j z)

set_option maxHeartbeats 2350000 in
/-- Lift simultaneous generic isomorphisms with coherent prescribed
values to a rational normalization for all ordered pairs.

Blueprint: harish_chandra.rational_cocycle
-/
theorem IsRationalCocycle.of_simultaneous
    {G : ComplexAffineGroup K} (hG : G.IsReductive)
    (hr : ∀ i, G.IsRational (ρ i)) (ha : ∀ i, G.FiniteMultiplicities (ρ i))
    {S : Set Ω} (hd : ∀ f ∈ R, (∀ z ∈ S, f z = 0) → f x = 0)
    (hi : ∀ i, ∀ z ∈ S, (joint (ρ i) (σ i z)).IsIrreducible)
    (T : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x))
    (p : I) (hp : ∀ i, r p i) (hnz : ∀ i, T p i ≠ 0)
    (hm : ∀ i j, r i j → T p j = (T i j).comp (T p i))
    (F : ∀ i j, Ω → (ρ i).IntertwiningMap (ρ j))
    (ht : ∀ i j, r i j →
      HasOperatorValue R S x (F i j) (Hom.group (T i j)) ∧
      (∀ z ∈ S, ∀ X v, F i j z (σ i z X v) = σ j z X (F i j z v)) ∧
      ∀ z ∈ S, Function.Bijective (F i j z)) :
    ∃ A, IsRationalCocycle (ρ := ρ) σ S A ∧
      ∀ i j, r i j → HasOperatorValue R S x (A i j) (Hom.group (T i j)) := by
  classical
  have hf (i) := ht p i (hp i)
  have hj (i) := (hf i).2.2
  let B : ∀ i, Ω → (ρ i).IntertwiningMap (ρ p) := fun i z ↦
    if hz : z ∈ S then ((F p i z).ofBijective (hj i z hz)).symm.toIntertwiningMap else 0
  have h₁ (i) (z) (hz : z ∈ S) (v) : B i z (F p i z v) = v := by
    unfold B
    rw [dif_pos hz]
    exact ((F p i z).ofBijective (hj i z hz)).symm_apply_apply _
  have h₂ (i) (z) (hz : z ∈ S) (w) : F p i z (B i z w) = w := by
    unfold B
    rw [dif_pos hz]
    exact ((F p i z).ofBijective (hj i z hz)).apply_symm_apply _
  let A := fun i j z ↦ (F p j z).comp (B i z)
  have h₃ (i j) (z) (hz : z ∈ S) (v) : A i j z (F p i z v) = F p j z v :=
    congrArg (F p j z) (h₁ i z hz v)
  have h₄ (i j) (z) (hz : z ∈ S) (X v) :
      A i j z (σ i z X v) = σ j z X (A i j z v) := by
    obtain ⟨u,rfl⟩ := (hj i z hz).2 v
    rw [h₃ i j z hz,← (hf i).2.1 z hz,h₃ i j z hz,(hf j).2.1 z hz]
  refine ⟨A,⟨?_,h₄,?_,?_⟩,?_⟩
  · intro i j v f
    exact (hf i).1.rational_transition (hf j).1 hG (hr p) (hr i) (ha p) (ha i) (ha j)
      hd (fun z hz ↦ (hj i z hz).1) (h₂ i) v f
  · exact fun i z hz ↦ DFunLike.ext _ _ (h₂ i z hz)
  · intro i j k z hz
    refine DFunLike.ext _ _ fun v ↦ ?_
    exact (h₃ j k z hz (B i z v)).symm
  · intro i j hij
    obtain ⟨hij',hl,_⟩ := ht i j hij
    have hn : Hom.group (T p j) ≠ 0 := fun h₀ ↦ (hnz j)
      (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun h₀ v)
    have he : (Hom.group (T i j)).comp (Hom.group (T p i)) = Hom.group (T p j) :=
      congrArg Hom.group (hm i j hij).symm
    exact (hf i).1.cancel_composite hij' (hf j).1 hn he hG (hr p) (hr i) (ha i)
      (σ i) (σ j) (hi i) (hi j) hl (A i j) (h₄ i j) (h₃ i j)

set_option maxHeartbeats 2350000 in
/-- A coherent system of nonzero specializations lifts to one rational
cocycle. No choice of a distinguished compact type is involved.

Blueprint: harish_chandra.rational_cocycle
-/
theorem IsLineSpecialization.rational_cocycle [Finite I]
    {σ : ∀ i, ℂ → g →ₗ⁅ℂ⁆ End ℂ (V i)} {x : ℂ}
    {G : ComplexAffineGroup K} (hG : G.IsReductive)
    (hr : ∀ i, G.IsRational (ρ i)) (ha : ∀ i, G.FiniteMultiplicities (ρ i))
    (hs : ∀ i, {z | ¬(joint (ρ i) (σ i z)).IsIrreducible}.Countable)
    (T : ∀ i j, Hom (ρ i) (σ i x) (ρ j) (σ j x))
    (h : ∀ i j, r i j → T i j ≠ 0 ∧ IsLineSpecialization x (σ i) (σ j) (T i j))
    (p : I) (hp : ∀ i, r p i) (hm : ∀ i j, r i j → T p j = (T i j).comp (T p i)) :
    ∃ (S : Set ℂ) (A : ∀ i j, ℂ → (ρ i).IntertwiningMap (ρ j)),
      Sᶜ.Countable ∧ x ∉ S ∧ IsRationalCocycle σ S A ∧
      ∀ i j, r i j → HasOperatorValue (Algebra.adjoin ℂ
        (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))) S x (A i j) (Hom.group (T i j)) := by
  classical
  obtain ⟨S,F,hS,hx,hi,ht⟩ := simultaneous hs T h
  have hInf : S.Infinite := by simpa only [compl_compl] using complement_infinite hS
  obtain ⟨A,hA,hT⟩ := IsRationalCocycle.of_simultaneous hG hr ha
    (zero_on_infinite_line hInf x) hi T p hp (fun i ↦ (h p i (hp i)).1) hm F ht
  exact ⟨S,A,hS,hx,hA,hT⟩

end Langlands.HarishChandra
