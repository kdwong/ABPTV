import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm

/-! # The compact and noncompact brackets on restricted actions -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {W U : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
  {X : ι → g} {a d : ι → ι → ι → ℝ} {h : ι} {Y : ι → Module.End ℝ W}
  {T : ι → Module.End ℝ U} {F : ι → W →ₗ[ℝ] U} {f : W →ₗ[ℝ] V} {j : U →ₗ[ℝ] V}

/-- Bracket with real coefficients in a complex Lie action.

Blueprint: harish_chandra.adapted_actions
-/
theorem bracket_action (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    {A B : g} {b : ι → ℝ} (he : ⁅A,B⁆ = ∑ k, (b k : ℂ) • X k) (v : V) :
    σ A (σ B v) - σ B (σ A v) = ∑ k, b k • σ (X k) v := by
  have hh := σ.map_lie A B
  rw [he,map_sum,LieRing.of_associative_ring_bracket] at hh
  have hv := LinearMap.congr_fun hh.symm v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply] at hv
  exact hv.trans (Finset.sum_congr rfl fun k _ ↦ IsScalarTower.algebraMap_smul ℂ (b k) _)

/-- The compact brackets on the real subspace.

Blueprint: harish_chandra.adapted_actions
-/
theorem IsAdapted.compact_action (ha : IsAdapted P z X d a h)
    (hi : Function.Injective f)
    (hf : ∀ i w, f (Y i w) = σ (P.embedding (z i)) (f w)) (i l : ι) (w : W) :
    Y i (Y l w) - Y l (Y i w) = ∑ k, d i l k • Y k w := by
  apply hi
  simp only [map_sub,map_sum,map_smul,hf]
  exact bracket_action σ (X := fun k ↦ P.embedding (z k)) (ha.compact i l) _

/-- The bracket of the compact and noncompact directions.

Blueprint: harish_chandra.adapted_actions
-/
theorem IsAdapted.mixed_action (ha : IsAdapted P z X d a h)
    (hi : Function.Injective j)
    (hf : ∀ i w, f (Y i w) = σ (P.embedding (z i)) (f w))
    (hj : ∀ i u, j (T i u) = σ (P.embedding (z i)) (j u))
    (hF : ∀ i w, j (F i w) = σ (X i) (f w)) (i l : ι) (w : W) :
    T i (F l w) = F l (Y i w) + ∑ k, a i l k • F k w := by
  apply hi
  simp only [map_add,map_sum,map_smul,hj,hF,hf]
  exact (sub_eq_iff_eq_add'.mp (bracket_action σ (ha.mixed i l) _))

omit [IsScalarTower ℝ ℂ V] in
/-- Vanishing directions on the grading row.

Blueprint: harish_chandra.adapted_actions
-/
theorem IsAdapted.grading_action (ha : IsAdapted P z X d a h)
    (hi : Function.Injective f) (hi' : Function.Injective j)
    (hf : ∀ i w, f (Y i w) = σ (P.embedding (z i)) (f w))
    (hF : ∀ i w, j (F i w) = σ (X i) (f w)) (i : ι) :
    1 ≤ 2 * a i h i ∨ (a i h i = 0 ∧ (Y i = 0 ∨ F i = 0)) := by
  rcases ha.grading i with h₁ | ⟨h₀,hi₀⟩
  · exact Or.inl h₁
  refine Or.inr ⟨h₀,?_⟩
  rcases hi₀ with h₁ | h₁
  · left
    ext w
    apply hi
    simp [hf,h₁]
  right
  ext w
  apply hi'
  simp [hF,h₁]

end Langlands.HarishChandra.Casimir
