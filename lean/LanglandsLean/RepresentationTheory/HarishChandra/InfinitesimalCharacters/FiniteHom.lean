import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.WordGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
import Mathlib.RingTheory.Polynomial.Basic

/-! # Hom spaces and the central action on Harish-Chandra modules -/

noncomputable section

open Langlands.RealCoveringGroups Polynomial

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- Evaluate on a finite generating set, with a separate finite-dimensional
space of possible images for each generator.

Blueprint: harish_chandra.finite_hom
-/
theorem finite_hom (h : IsGKModule P ρ σ) (hf : IsFinitelyGeneratedLieAction σ)
    (ha : P.group.FiniteMultiplicities τ) (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W) :
    Module.Finite ℂ (Hom ρ σ τ δ) := by
  classical
  obtain ⟨F, _, hF⟩ := word_generators ρ hf 0
  choose S hS he using fun i : F ↦ finite_images P.reductive ha h.1 i.val
  let ev : Hom ρ σ τ δ →ₗ[ℂ] ((i : F) → S i) := {
    toFun := fun T i ↦ ⟨T i.val, he i (Hom.group T)⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective ev := by
    intro T T' hT
    refine DFunLike.ext _ _ fun v ↦ ?_
    have hl : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (T.toLinearMap - T'.toLinearMap) := by
      rw [← hF]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨d,i⟩,rfl⟩
      have h₀ : T i.val = T' i.val := congrArg Subtype.val (congrFun hT i)
      change T (joint ρ σ d i.val) - T' (joint ρ σ d i.val) = 0
      rw [T.isIntertwining, T'.isIntertwining, h₀, sub_self]
    exact sub_eq_zero.mp (hl (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
  exact Module.Finite.of_injective ev hi

/-- Every endomorphism of a Harish-Chandra module is algebraic.

Blueprint: harish_chandra.finite_hom
-/
theorem endomorphism_polynomial (h : IsHarishChandraModule P ρ σ) (T : Hom ρ σ ρ σ) :
    ∃ b : Polynomial ℂ, b ≠ 0 ∧ aeval T.toLinearMap b = 0 := by
  have := finite_hom h.1 h.2.2 h.2.1 σ
  let e : Polynomial ℂ →ₗ[ℂ] Hom ρ σ ρ σ := {
    toFun := fun p ↦ ⟨aeval T.toLinearMap p, fun d ↦ LinearMap.ext fun v ↦
      (Jacquet.polynomial_intertwine
        (T := joint ρ σ d) (A := T.toLinearMap) (B := T.toLinearMap)
        (fun v ↦ (T.isIntertwining _ _ d v).symm) p v).symm⟩
    map_add' := fun p q ↦ DFunLike.ext _ _ fun v ↦ LinearMap.congr_fun
      (map_add (aeval T.toLinearMap) p q) v
    map_smul' := fun c p ↦ DFunLike.ext _ _ fun v ↦ LinearMap.congr_fun
      (map_smul (aeval T.toLinearMap) c p) v }
  by_contra! hn
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    exact fun b hb ↦ by_contradiction fun h0 ↦ hn b h0
      (congrArg Representation.IntertwiningMap.toLinearMap hb)
  exact Polynomial.not_finite (Module.Finite.of_injective e hi)

/-- The action of the fixed centre on a Harish-Chandra module.

Blueprint: harish_chandra.finite_hom
-/
theorem central_polynomial (h : IsHarishChandraModule P ρ σ) {a : g}
    (hf : ∀ k, P.adjoint k a = a) (hc : ∀ Z : g, ⁅a,Z⁆ = 0) :
    ∃ b : Polynomial ℂ, b ≠ 0 ∧ aeval (σ a) b = 0 := by
  have hg (k : K) (v : V) : σ a (ρ k v) = ρ k (σ a v) := by rw [h.1.2.1, hf]
  have hl (Z : g) (v : V) : σ a (σ Z v) = σ Z (σ a v) := by
    have he := congrArg σ (hc Z)
    rw [σ.map_lie, Ring.lie_def, map_zero, sub_eq_zero] at he
    exact LinearMap.congr_fun he v
  exact endomorphism_polynomial h (mkHom (σ a) hg hl)

end Langlands.HarishChandra
