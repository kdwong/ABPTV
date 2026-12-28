import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.DominantDamping
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremalPair
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularFrame

/-! # A frame for every ordinary exponent -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J K V g : Type*} [Fintype I] [Fintype J] [Group K]
  [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {H : I → g} {Z : J → P.group.Lie} {N : Set g} {X Y : g} {χ : ℂ} {μ : I → ℂ}
  {b : I → P.group.Coord} {c : J → P.group.Coord}

variable {a : g} {X₀ : J → g} {B : J → I → P.group.Coord}
    {C : Matrix J J P.group.Coord}

universe w

variable [DecidableEq J]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000 in
/-- A power of the extremal coefficient makes the scalar term accretive
for every ordinary weight.

Blueprint: harish_chandra.iwasawa_frame
-/
theorem iwasawa_frame (M : CompactRealForm P.group Z)
    (E : ExtremalPair P N H a X₀)
    (ha : IsIwasawaExpansion P N H Z a a b c)
    (hX : ∀ i, IsIwasawaExpansion P N H Z (X₀ i) 0 (B i) (C i))
    (hb : ∀ k i, 0 ≤ (P.group.point (M.a k) (b i)).re ∧
      (P.group.point (M.a k) (b i)).im = 0)
    (hc : ∀ k j, (P.group.point (M.a k) (c j)).im = 0)
    (hC : P.group.point 1 C.det ≠ 0)
    (h : IsGKModule P ρ σ) (q : Dual ℂ V)
    (hn : ∀ U ∈ N, ∀ v, q (σ U v) = 0)
    (hx : ∀ v, q (σ a v) = χ • q v)
    (hμ : ∀ i v, q (σ (H i) v) = μ i • q v) :
    ∃ d : P.group.Coord, P.group.point 1 d = 1 ∧
    RegularFrame (compactRestriction M.a M.continuous) 1 (fun j ↦ (Z j).val)
      ((LinearMap.mulLeft ℂ d).comp (inverseCoefficient h.1 q)) (σ a - χ • (1 : End ℂ V))
      (fun j ↦ σ (X₀ j)) := by
  obtain ⟨d,hd,hd₀,hd₁⟩ := E.coefficient ha hX
  obtain ⟨n,hn'⟩ := dominant_damping (fun k ↦ P.group.point (M.a k)) hb E.positive μ
  refine ⟨d^n,by rw [map_pow,hd,one_pow],⟨?_,?_⟩⟩
  · refine ⟨_,c,hn',hc,fun v ↦ ?_⟩
    rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,ha.action h q hn hx hμ,
      regular_weight hd₀]
    rfl
  choose t ht using hd₁
  refine ⟨fun i ↦ splitCoefficient (B i) μ - (n : P.group.Coord) * t i,C,?_,?_⟩
  · change P.group.point (M.a 1) C.det ≠ 0
    rwa [map_one]
  intro i v
  have he := (hX i).action h q hn
    (χ := 0) (fun y ↦ by rw [map_zero,LinearMap.zero_apply,map_zero,zero_smul]) hμ v
  rw [zero_smul,sub_zero] at he
  rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,he,regular_weight (ht i)]
  rfl

end Langlands.HarishChandra.Jacquet
