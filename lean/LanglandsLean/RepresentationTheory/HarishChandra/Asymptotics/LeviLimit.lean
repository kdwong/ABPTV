import LanglandsLean.RepresentationTheory.HarishChandra.Jets.SymbolDifferential

/-! # The Levi action on the fiber of the limiting representation -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g) (η : Module.Dual ℂ g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ η} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
  (hp : ∀ Y, η (A.j Y) = ν 1 (A.r Y) - ν 0 (A.r Y)) (hk : ∀ Z, η (P.embedding Z) = 0)

include h hν hp hk

set_option maxHeartbeats 750000 in
/-- A coordinate without a linear term recovers the corresponding
Levi differential, up to a scalar, on the fiber.

Blueprint: harish_chandra.levi_limit
-/
theorem IsCompactFamily.levi_limit (Y : l)
    (hy : let F := orbitCoordinate P η
          F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)}) :
    ∃ T ∈ operatorsAtInfinity (fun z ↦ joint ρ (σ z)),
      ∃ c : ℂ, ∀ v, q (T 0 v) = d Y (q v) + c • q v := by
  have h₀ (X : g) : orbitCoordinate P η X 1 = 0 := by
    rw [orbitCoordinate,map_one,Module.End.one_apply,sub_self]
  obtain ⟨U,B,hu,c,hc⟩ := IsSymbolLift.second_order (h.symbol_lift hν hp hk) h₀
    (h.symbol_differential hν hp hk) hy
  have hd := (h.symbol_lift hν hp hk (e.b Y)).difference hu h.separates
  refine ⟨_,hd,ν 0 Y + halfTrace A.r (A.t Y) - c,fun v ↦ ?_⟩
  change q (σ 0 (e.b Y) v - B 0 v) = _
  rw [map_sub,← A.jt,h.parabolic,show q (B 0 v) = c • q v from hc v]
  change d (A.r (A.t Y)) (q v) +
    (ν 0 (A.r (A.t Y)) + halfTrace A.r (A.t Y)) • q v - c • q v = _
  rw [A.rt,add_sub_assoc,sub_smul]

end Langlands.HarishChandra.Parabolic
