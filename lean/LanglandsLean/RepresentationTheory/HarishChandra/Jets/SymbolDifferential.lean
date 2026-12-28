import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.Jets.SymbolAlgebra
import Mathlib.Tactic.Abel

/-! # First derivatives of centered multipliers at the compact identity -/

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

set_option maxHeartbeats 650000 in
/-- The first differential of each centered symbol acts by a scalar on evaluation.

Blueprint: harish_chandra.symbol_differential
-/
theorem IsCompactFamily.symbol_differential (X Y : g) :
    ∃ c : ℂ, ∀ v, q (σ 0 X (affineSymbol η σ Y v)) = c • q v := by
  have hz (U : g) (v : V) : q (affineSymbol η σ U v) = 0 := by
    have he := (h.symbol_lift hν hp hk U).at_one v
    simpa only [orbitCoordinate,map_one,Module.End.one_apply,sub_self,zero_smul] using! he
  obtain ⟨Z,K₀,he⟩ := A.sum X
  let k := P.embedding K₀
  refine ⟨η ⁅k,Y⁆,fun v ↦ ?_⟩
  have hd : σ 1 k = σ 0 k :=
    P.group.differential_unique ((h.compatible 1).2.2 K₀) ((h.compatible 0).2.2 K₀)
  have hc (z : ℂ) : σ z ⁅k,Y⁆ v = σ z k (σ z Y v) - σ z Y (σ z k v) := by
    rw [(σ z).map_lie]
    rfl
  have eq : σ 0 k (affineSymbol η σ Y v) =
      affineSymbol η σ Y (σ 0 k v) + affineSymbol η σ ⁅k,Y⁆ v + η ⁅k,Y⁆ • v := by
    simp only [affineSymbol,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_sub,map_smul,hc,hd]
    abel
  rw [he,map_add,LinearMap.add_apply,map_add,h.parabolic,hz,map_zero,zero_add]
  change q (σ 0 k (affineSymbol η σ Y v)) = _
  rw [eq,map_add,map_add,hz,hz,zero_add,zero_add,map_smul]

end Langlands.HarishChandra.Parabolic
