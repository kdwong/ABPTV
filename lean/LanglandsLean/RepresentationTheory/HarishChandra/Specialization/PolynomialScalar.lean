import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter

/-! # Specialization of a generically scalar endomorphism -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "R" => Algebra.adjoin ℂ (Set.range (fun a : Dual ℂ ℂ ↦ (a : ℂ → ℂ)))

/-- Scalar action extends to every parameter by a polynomial identity
on ordinary matrix coefficients.

Blueprint: harish_chandra.polynomial_scalar
-/
theorem scalar_polynomial_family (T : ℂ → End ℂ V)
    (hp : ∀ (v : V) (f : Dual ℂ V), (fun z ↦ f (T z v)) ∈ R)
    {S : Set ℂ} (hs : S.Infinite) (ht : ∀ z ∈ S, ∃ c : ℂ, ∀ v, T z v = c • v) (x : ℂ) :
    ∃ c : ℂ, ∀ v, T x v = c • v := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0,fun _ ↦ h.elim _ _⟩
  | inr h =>
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    refine ⟨l (T x v),fun w ↦ sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      fun f ↦ ?_)⟩
    rw [map_sub,map_smul,smul_eq_mul]
    refine zero_on_infinite_line hs x (fun z ↦ f (T z w) - l (T z v) * f w)
      ((R).sub_mem (hp w f) ((R).mul_mem (hp v l) ((R).algebraMap_mem (f w)))) ?_
    intro z hz
    obtain ⟨a,ha⟩ := ht z hz
    rw [ha,ha,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul,mul_one,sub_self]

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

/-- The endomorphisms are scalar even at exceptional parameters
where the joint representation may be reducible.

Blueprint: harish_chandra.polynomial_scalar
-/
theorem scalar_simple_line (hG : G.IsReductive) (h : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ) (σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V)
    (hs : {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable)
    (T : ℂ → End ℂ V) (hk : ∀ z k v, T z (ρ k v) = ρ k (T z v))
    (hg : ∀ z X v, T z (σ z X v) = σ z X (T z v))
    (hp : ∀ (v : V) (f : Dual ℂ V), (fun z ↦ f (T z v)) ∈ R) (x : ℂ) :
    ∃ c : ℂ, ∀ v, T x v = c • v := by
  refine scalar_polynomial_family T hp (complement_infinite hs) (fun z hz ↦ ?_) x
  have : (joint ρ (σ z)).IsIrreducible := not_not.mp hz
  exact scalar_endomorphism hG h ha (mkHom (T z) (hk z) (hg z))

end Langlands.HarishChandra
