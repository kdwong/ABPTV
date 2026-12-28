import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremalPair
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorPowerExists
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantProjection

/-! # The extremal vector in a tensor power of the adjoint module -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe v
variable {K I J : Type*} [Group K] {g : Type v} [LieRing g] [LieAlgebra ℂ g]
  {n : ℕ} {N : Set g} {H : I → g} {a : g} {X : J → g}

set_option maxHeartbeats 2200000 in
/-- An extremal pair from a complement stable under the opposite directions.

Blueprint: harish_chandra.adjoint_extremal
-/
theorem adjoint_extremal (P : HarishChandraPair K g)
    (p : g →ₗ[ℂ] Fin n → ℂ) (f : Fin n → g)
    (hp : ∀ i j, p (f i) j = if i = j then 1 else 0)
    {b : Fin n → ℂ} (hf : ∀ i, ⁅a,f i⁆ = b i • f i)
    (ha : ∀ y, p y = 0 → p ⁅a,y⁆ = 0)
    (hN : ∀ U ∈ N, (∃ t : ℂ, t ≠ 0 ∧ ⁅a,U⁆ = t • U) ∧
      ∀ y, p y = 0 → p ⁅U,y⁆ = 0)
    (hH : ∀ i y, p y = 0 → p ⁅H i,y⁆ = 0)
    (hX : ∀ j i, ⁅X j,f i⁆ ∈ Submodule.span ℂ (Set.range f))
    (hpos : ∀ k, 0 < (∑ i, p ⁅H k,f i⁆ i).re) :
    Nonempty (ExtremalPair.{v} P N H a X) := by
  have := P.finite
  let σ := LieAlgebra.ad ℂ g
  have hh : IsGKModule P P.adjoint σ := ⟨P.rational,P.map_lie,P.differential⟩
  obtain ⟨T⟩ := pair_tensor_power hh n
  let w := (n.factorial : ℂ)⁻¹ • T.pure.alternatization f
  let l := T.linearForms.symm (Matrix.detRowAlternating.compLinearMap p).toMultilinearMap
  let t (Y : g) := ∑ i, p ⁅Y,f i⁆ i
  have hq (Y : g) (hY : ∀ y, p y = 0 → p ⁅Y,y⁆ = 0) (y) :
      l (T.differential Y y) = t Y • l y :=
    T.determinant_weight p Y (Matrix.of fun i j ↦ p ⁅Y,f j⁆ i)
      (projected_matrix hp (A := σ Y) hY) y
  have hv (Y : g) (hY : ∀ i, ⁅Y,f i⁆ ∈ Submodule.span ℂ (Set.range f)) :
      T.differential Y w = t Y • w := by
    have he := T.alternating_weight Y f (fun i j ↦ p ⁅Y,f i⁆ j)
      (projected_subspace hp (A := σ Y) hY)
    unfold w
    rw [map_smul,he,smul_comm]
  refine ⟨⟨T.W,T.compact,T.differential,T.compatible,w,l,T.determinant_normalization p f hp,
    (fun k ↦ t (H k)),hpos,t a,(fun j ↦ t (X j)),?_,fun i ↦ hq _ (hH i),hq a ha,
    hv a ?_,fun j ↦ hv _ (hX j)⟩⟩
  · intro U hU y
    obtain ⟨⟨s,hs,he⟩,hu⟩ := hN U hU
    have hz : t U = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ projected_zero_diagonal hp
        (A := σ U) (B := σ a) ha (b := b) hf hs ?_ i
      intro v
      have hc := congrArg σ he
      rw [σ.map_lie,Ring.lie_def,map_smul] at hc
      exact LinearMap.congr_fun hc v
    rw [hq U hu,hz,zero_smul]
  intro i
  rw [hf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Langlands.HarishChandra.Jacquet
