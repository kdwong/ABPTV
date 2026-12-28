import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.LeastEigenvalue
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RestrictedLaplacian
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.AdaptedActions

/-! # Compact eigenspaces and finite evaluation -/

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
  {X : ι → g} {d a : ι → ι → ι → ℝ} {l : ι}
  {I : Type*} [Fintype I] {q : I → Module.Dual ℝ V} {e : ι → I → I → ℝ}
  {L b c : ℝ} {R : ι → ι → ℝ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "C₀" => laplacian (fun i ↦ σ (P.embedding (z i)))

set_option maxHeartbeats 2400000 in
/-- Finite evaluation on a compact eigenspace yields a uniform bound in the
ambient pair module.

Blueprint: harish_chandra.least_space_bound
-/
theorem IsCompactForm.least_space_bound (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (ha : IsAdapted P z X d a l)
    (hsep : ∀ v : V, v ≠ 0 → ∃ k m, q m (ρ k v) ≠ 0)
    (he : ∀ i m v, q m (σ (X i) v) - q m (σ (P.embedding (z i)) v) =
      ∑ j, e i m j * q j v)
    (W U : Subrepresentation ρ)
    [Module.Finite ℂ W.toSubmodule] [Module.Finite ℂ U.toSubmodule]
    (hw : ∃ w ∈ W, w ≠ 0) (hw' : W.toSubmodule ≤ U.toSubmodule)
    (hX : ∀ i, ∀ w ∈ W.toSubmodule, σ (X i) w ∈ U.toSubmodule)
    (hc : 1 ≤ c) (hc' : ∀ w ∈ W, C₀ w = (c : ℂ) • w)
    (hmin : ∀ r : ℝ, ∀ w ∈ U, w ≠ 0 → C₀ w = (r : ℂ) • w → c ≤ r)
    (hR : ∀ j l, R j l = -(∑ i, ∑ k, a i j k * a i k l))
    (hb : 1 ≤ b) (hL : 0 ≤ L)
    (he' : ∀ i m, (∑ k, |e i m k|) ≤ b - 1) (hd' : ∀ i j, (∑ k, |d i j k|) ≤ b)
    (hL' : ∀ j, (∑ i, ∑ k, |-2 * a i j k|) + ∑ k, |R j k| ≤ L) :
    let n : ℝ := Fintype.card ι
    c ≤ (8 * ((n*b^2+L*b)^4+n*L*(b+3)*b*(n*(L*b)*(L*(L*b))+1)))^2 := by
  have := Module.Finite.trans (R := ℝ) ℂ U.toSubmodule
  let Y (i) := (compactDifferential (finite_rational h.1 W) (z i)).restrictScalars ℝ
  let T (i) := (compactDifferential (finite_rational h.1 U) (z i)).restrictScalars ℝ
  let f := W.toSubmodule.subtype.restrictScalars ℝ
  let j := U.toSubmodule.subtype.restrictScalars ℝ
  let J := (Submodule.inclusion hw').restrictScalars ℝ
  let F (i) := ((σ (X i)).restrict (hX i)).restrictScalars ℝ
  have hf (i w) : f (Y i w) = σ (P.embedding (z i)) (f w) :=
    restricted_differential h W (z i) w
  have hj (i w) : j (T i w) = σ (P.embedding (z i)) (j w) :=
    restricted_differential h U (z i) w
  have hF (i w) : j (F i w) = σ (X i) (f w) := rfl
  have hfi : Function.Injective f := W.toSubmodule.subtype_injective
  have hji : Function.Injective j := U.toSubmodule.subtype_injective
  have ht (r : ℝ) (v : U.toSubmodule) (hv : v ≠ 0) (hv' : laplacian T v = r • v) :
      c ≤ r := by
    apply hmin r v.val v.property (fun e ↦ hv (Subtype.ext e))
    rw [← laplacian_submodule z h U v, hv']
    exact (IsScalarTower.algebraMap_smul ℂ r v.val).symm
  have hy (w : W.toSubmodule) : laplacian Y w = c • w := by
    apply Subtype.ext
    rw [laplacian_submodule z h W w,hc' w.val w.property]
    exact IsScalarTower.algebraMap_smul ℂ c w.val
  obtain ⟨B,hB⟩ := hz.positive U.toSubmodule (finite_rational h.1 U)
  obtain ⟨B',hB'⟩ := hz.positive W.toSubmodule (finite_rational h.1 W)
  have hn : ∃ m, ((q m).comp j).comp J ≠ 0 := by
    obtain ⟨w,hw,h₀⟩ := hw
    obtain ⟨k,m,hm⟩ := hsep w h₀
    exact ⟨m,fun hh ↦ hm (LinearMap.congr_fun hh ⟨_,W.apply_mem_toSubmodule k hw⟩)⟩
  refine least_eigenvalue (e := e) (P := F) ht hy hc B' hB' B hB J
    (fun m ↦ (q m).comp j) hn ?_ (ha.compact_action hfi hf) (ha.mixed_action hji hf hj hF)
    hR ha.skew l ha.diagonal (ha.grading_action hfi hji hf hF) hb hL he' hd' hL'
  intro i m w
  change q m (σ (X i) (f w)) - q m (f (Y i w)) = ∑ k, e i m k * q k (f w)
  rw [hf, he]

end Langlands.HarishChandra.Casimir
