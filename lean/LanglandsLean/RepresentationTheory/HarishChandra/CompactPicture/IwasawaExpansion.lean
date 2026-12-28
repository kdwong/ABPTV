import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularOperator

/-! # Iwasawa coefficients for arbitrary ordinary forms -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J K V g : Type*} [Fintype I] [Fintype J] [Group K]
  [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {H : I → g} {Z : J → P.group.Lie} {N : Set g} {X Y : g} {χ : ℂ} {μ : I → ℂ}
  {b : I → P.group.Coord} {c : J → P.group.Coord}

/-- The expansion of an adjoint translate modulo the prescribed radical.

Blueprint: harish_chandra.iwasawa_expansion
-/
def IsIwasawaExpansion (P : HarishChandraPair K g) (N : Set g)
    (H : I → g) (Z : J → P.group.Lie) (X Y : g)
    (b : I → P.group.Coord) (c : J → P.group.Coord) : Prop :=
  ∀ k, ∃ U ∈ Submodule.span ℂ N, P.adjoint k⁻¹ X =
    Y + U + (∑ i, P.group.point k (b i) • H i) -
      ∑ j, P.group.point k (c j) • P.embedding (Z j)

/-- Contraction of the split coefficients with a weight.

Blueprint: harish_chandra.iwasawa_expansion
-/
def splitCoefficient {R : Type*} [AddCommGroup R] [Module ℂ R] (b : I → R) (μ : I → ℂ) :
    R := ∑ i, μ i • b i

set_option maxHeartbeats 850000 in
/-- The Iwasawa formula obtained directly from the ordinary equations.

Blueprint: harish_chandra.iwasawa_differential
-/
theorem IsIwasawaExpansion.action (he : IsIwasawaExpansion P N H Z X Y b c)
    (h : IsGKModule P ρ σ) (q : Dual ℂ V)
    (hn : ∀ U ∈ N, ∀ v, q (σ U v) = 0)
    (hx : ∀ v, q (σ Y v) = χ • q v)
    (hμ : ∀ i v, q (σ (H i) v) = μ i • q v) (v : V) :
    inverseCoefficient h.1 q ((σ X - χ • (1 : End ℂ V)) v) =
      regularOperator (splitCoefficient b μ) (regularField (fun j ↦ (Z j).val) c)
        (inverseCoefficient h.1 q v) := by
  let F := inverseCoefficient h.1 q
  apply P.group.separates
  intro k
  let w := ρ k⁻¹ v
  let l : Dual ℂ g := q.comp ((LinearMap.applyₗ w).comp σ.toLinearMap)
  obtain ⟨U,hu,heq⟩ := he k
  have hz : Submodule.span ℂ N ≤ LinearMap.ker l :=
    Submodule.span_le.mpr (fun y hy ↦ hn y hy w)
  have hl : l U = 0 := hz hu
  have hx' : l Y = χ • q w := hx w
  have hμ' (i) : l (H i) = μ i • q w := hμ i w
  have hc (j) : l (P.embedding (Z j)) = -P.group.point k ((Z j).val (F v)) := by
    unfold F
    rw [inverseCoefficient_derivative h,neg_neg]
    rfl
  have he' := congrArg l heq
  rw [map_sub,map_add,map_add,hl,add_zero,hx',map_sum,map_sum] at he'
  simp only [map_smul,hμ',hc,smul_neg,Finset.sum_neg_distrib,sub_neg_eq_add] at he'
  change _ = P.group.point k (splitCoefficient b μ * F v +
    regularField (fun j ↦ (Z j).val) c (F v))
  rw [inverseCoefficient_point,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,
    map_sub,map_smul,h.2.1,map_sub,map_smul]
  change l (P.adjoint k⁻¹ X) - χ • q w = _
  rw [he',map_add,map_mul,regularField_apply,splitCoefficient,map_sum,map_sum,
    Finset.sum_mul,add_assoc,add_sub_cancel_left]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_assoc,mul_left_comm]
    unfold F w
    rw [inverseCoefficient_point]
  · exact Finset.sum_congr rfl fun j _ ↦ (map_mul (P.group.point k) _ _).symm

end Langlands.HarishChandra.Jacquet
