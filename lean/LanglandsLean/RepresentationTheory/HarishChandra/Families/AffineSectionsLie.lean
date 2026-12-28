import LanglandsLean.RepresentationTheory.HarishChandra.Families.VectorPolynomial
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration

/-! # Affine Lie actions on polynomial sections in one parameter -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "PV" => PolynomialModule ℂ V
local notation "ev" => PolynomialModule.eval (R := ℂ) (M := V)

/-- Monomials with coefficients in a countable spanning set suffice.

Blueprint: harish_chandra.affine_sections_lie
-/
theorem polynomial_countable {s : Set V} (hs : s.Countable) (hv : Submodule.span ℂ s = ⊤) :
    ∃ F : Set PV, F.Countable ∧ Submodule.span ℂ F = ⊤ := by
  let F := ⋃ n : ℕ, PolynomialModule.lsingle ℂ n '' s
  refine ⟨F,Set.countable_iUnion fun n ↦ hs.image _,top_unique fun f hf ↦ ?_⟩
  clear hf
  induction f using PolynomialModule.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single n x =>
    have hle : Submodule.span ℂ s ≤
        (Submodule.span ℂ F).comap (PolynomialModule.lsingle ℂ n) :=
      Submodule.span_le.mpr fun _ hx ↦ Submodule.subset_span
        (Set.mem_iUnion.mpr ⟨n,Set.mem_image_of_mem _ hx⟩)
    exact hle (show x ∈ Submodule.span ℂ s from hv.symm ▸ Submodule.mem_top)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] {σ : ℂ → u →ₗ⁅ℂ⁆ End ℂ V}
  {A : ℂ → End ℂ V}

/-- The bracket follows from the bracket in each fibre.

Blueprint: harish_chandra.affine_sections_lie
-/
theorem affine_action (h : ∀ X z, σ z X = σ 0 X + z • (σ 1 X - σ 0 X)) :
    ∃ δ : u →ₗ⁅ℂ⁆ End ℂ PV, ∀ X z f, ev z (δ X f) = σ z X (ev z f) := by
  let D (X) := affineLift (fun z ↦ σ z X)
  have he (X z f) : ev z (D X f) = σ z X (ev z f) :=
    eval_affineLift (A := fun z ↦ σ z X) (h X) z f
  refine ⟨{ toFun := D, map_add' := ?_, map_smul' := ?_, map_lie' := ?_ },he⟩
  · intro X Y
    refine LinearMap.ext fun f ↦ eval_ext Set.infinite_univ fun z _ ↦ ?_
    rw [LinearMap.add_apply,map_add,he,he,he,map_add,LinearMap.add_apply]
  · intro c X
    refine LinearMap.ext fun f ↦ eval_ext Set.infinite_univ fun z _ ↦ ?_
    rw [RingHom.id_apply,LinearMap.smul_apply,map_smul,he,he,map_smul,LinearMap.smul_apply]
  · intro X Y
    refine LinearMap.ext fun f ↦ eval_ext Set.infinite_univ fun z _ ↦ ?_
    simp only [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,
      map_sub,he,LieHom.map_lie]

/-- Every fibrewise endomorphism commutes with the scalar parameter.

Blueprint: harish_chandra.affine_sections_lie
-/
theorem commutes_parameter {D : End ℂ PV} (h : ∀ z f, ev z (D f) = A z (ev z f)) (f) :
    parameter V (D f) = D (parameter V f) := by
  refine eval_ext Set.infinite_univ fun z _ ↦ ?_
  rw [eval_parameter,h,h,eval_parameter,map_smul]

/-- Fixed grading weights persist on sections.

Blueprint: harish_chandra.affine_sections_lie
-/
theorem affine_grading {D B : End ℂ PV} {X : ℂ → End ℂ V}
    (hD : ∀ z f, ev z (D f) = X z (ev z f))
    (hB : ∀ z f, ev z (B f) = A z (ev z f)) {t : ℂ}
    (ht : ∀ z v, A z (X z v) - X z (A z v) = t • X z v) (f) :
    B (D f) - D (B f) = t • D f := by
  refine eval_ext Set.infinite_univ fun z _ ↦ ?_
  rw [map_sub,map_smul,hB,hD,hD,hB,ht]

end Langlands.HarishChandra.Jacquet
