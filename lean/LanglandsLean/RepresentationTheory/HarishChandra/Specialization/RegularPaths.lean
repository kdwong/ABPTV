import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPullback
import Mathlib.Logic.Relation

/-! # Detection and regular specialization along oriented strings -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module Relation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

open Jacquet

/-- Pullback of a nonzero eigenform is nonzero under the injectivity hypothesis.

Blueprint: harish_chandra.regular_paths
-/
theorem Jacquet.eigenforms_of_injection {D V W : Type*} [Monoid D]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ D V} {τ : Representation ℂ D W}
    {N : Set D} {u : D} {χ : ℂ} (T : π.IntertwiningMap τ)
    (ht : Set.InjOn T.toLinearMap.dualMap (eigenforms τ N u χ : Set _))
    (he : eigenforms τ N u χ ≠ ⊥) : eigenforms π N u χ ≠ ⊥ := by
  obtain ⟨f,hf,h⟩ := (Submodule.ne_bot_iff _).mp he
  exact (Submodule.ne_bot_iff _).mpr ⟨_,pullback_mem T hf,fun hz ↦ h
    (ht hf (Submodule.zero_mem _) (hz.trans (map_zero _).symm))⟩

namespace IsRegularSpecialization

variable {Ω I K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {ρ : ∀ i, Representation ℂ K (V i)}
  {σ : ∀ i, Ω → g →ₗ⁅ℂ⁆ End ℂ (V i)}
  {G : ComplexAffineGroup K} (hG : G.IsReductive) (hr : ∀ i, G.IsRational (ρ i))
  (ha : ∀ i, G.FiniteMultiplicities (ρ i))
  {R : Subalgebra ℂ (Ω → ℂ)} {S : Set Ω} {x : Ω}
  {N : Set (FreeMonoid (K ⊕ g))} {u : FreeMonoid (K ⊕ g)} {χ : ℂ}
  {r : I → I → Prop}
  (hstep : ∀ i j, r i j → ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x),
    IsRegularSpecialization R S x (σ i) (σ j) T ∧
    Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _))

include hG hr ha hstep

/-- The empty string and composition extend the adjacent maps to all
comparable vertices.

Blueprint: harish_chandra.regular_paths
-/
theorem path {i j : I} (h : ReflTransGen r i j) :
    ∃ T : Hom (ρ i) (σ i x) (ρ j) (σ j x),
      IsRegularSpecialization R S x (σ i) (σ j) T ∧
      Set.InjOn T.toLinearMap.dualMap (eigenforms (joint (ρ j) (σ j x)) N u χ : Set _) := by
  induction h with
  | refl => exact ⟨_,identity R S x _,fun _ _ _ _ he ↦ he⟩
  | tail _ h ih =>
    obtain ⟨T,ht,hit⟩ := ih
    obtain ⟨A,hA,hj⟩ := hstep _ _ h
    exact ⟨A.comp T,hA.comp ht hG (hr i) (ha _),pullback_comp _ _ hit hj⟩

end IsRegularSpecialization

end Langlands.HarishChandra
