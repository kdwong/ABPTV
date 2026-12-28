import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralMatrix
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CovariantBlocks
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.JointDiagonal
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedByTraces

/-! # Ordinary exponent bounds from the scalar action of traces -/

noncomputable section

open LieAlgebra Module Matrix Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe γ

variable {g : Type γ} {K u n : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [LieRing n] [LieAlgebra ℂ n] [HasCentralRadical ℂ g]
  {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (hr : IsRegularRefinement i H Δ S j)
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {a : Submodule ℂ g} {B : Finset g}

include hr in
set_option maxHeartbeats 2000000 in
/-- Scalarity for covariant matrices bounds all ordinary exponents. The matrix
is constructed by simultaneous diagonalization and the full central orbits.

Blueprint: harish_chandra.refined_bounds
-/
theorem IsRegularRefinement.bounded (hI : IsIwasawa P i a H B)
    (h : IsGKModule P ρ σ) (had : P.group.FiniteMultiplicities ρ)
    (ht : ∀ {ι : Type γ} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι g), IsCovariant P A →
      ∀ d : ℕ, 0 < d → ∃ c : ℂ, ∀ v, (A.map σ ^ d).trace v = c • v) :
    ∃ b c : ℝ, HasBoundedExponents ρ σ i H b c := by
  classical
  have := P.finite
  let t := {X : g | ⁅Δ,X⁆ = 0}
  have hc (X Y : t) : Commute (ad ℂ g X.val) (ad ℂ g Y.val) := by
    have hh := (ad ℂ g).map_lie X.val Y.val
    rw [hr.abelian _ X.property _ Y.property,map_zero] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨I,e,he⟩ := joint_diagonal (fun X : t ↦ ad ℂ g X.val) hc
    (fun X ↦ hr.semisimple _ X.property)
  have : Finite I := Module.Finite.finite_basis e
  let _ := Fintype.ofFinite I
  obtain ⟨A,hA,ho,hd,hs⟩ := hr.coordinates P e (fun X hX ↦ he ⟨X,hX⟩)
  obtain ⟨Z,hZ,hz,hB⟩ := central_matrix P
  let M := fromBlocks A 0 0 (Matrix.diagonal (Subtype.val : Z → g))
  have hm := hA.blocks hB
  let L := LinearMap.range j.toLinearMap ⊔ Submodule.span ℂ S
  have hmo : ∀ k l, k ≠ l → M k l ∈ L := by
    rintro (k | k) (l | l) hkl
    · exact ho k l (fun e ↦ hkl (congrArg Sum.inl e))
    · exact L.zero_mem
    · exact L.zero_mem
    change Matrix.diagonal (Subtype.val : Z → g) k l ∈ L
    rw [diagonal_apply_ne _ (show k ≠ l from fun e ↦ hkl (congrArg Sum.inr e))]
    exact L.zero_mem
  have hmd : ∀ k, ⁅Δ,M k k⁆ = 0 := by
    rintro (k | k)
    · exact hd k
    change ⁅Δ,Matrix.diagonal (Subtype.val : Z → g) k k⁆ = 0
    rw [diagonal_apply_eq]
    exact hZ k.val k.property Δ
  have hms : L ⊔ Submodule.span ℂ (Set.range fun k ↦ M k k) = ⊤ := by
    refine top_unique (hs.ge.trans (sup_le (sup_le le_sup_left
      (le_sup_of_le_right (hz.trans (Submodule.span_mono ?_)))) (le_sup_of_le_right
        (Submodule.span_mono ?_))))
    · intro X hX
      exact ⟨Sum.inr (⟨X,hX⟩ : Z),diagonal_apply_eq _ _⟩
    rintro _ ⟨k,rfl⟩
    exact ⟨Sum.inl k,rfl⟩
  exact hr.toIsRefinement.bounded_by_traces M hmo hms hmd hI h had (ht M hm)

end Langlands.HarishChandra.Osborne
