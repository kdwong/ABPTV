import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SampleEquations
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CoordinateKernel

/-! # Extending divisibility from the kernel of evaluation -/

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

variable {D : Set ℂ} {f : D → Module.Dual ℂ V} {U U' S : Submodule ℂ V} {b : Set g}

include h

include hν hp hk

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Relative equations and genuine radical equations suffice on all vectors.

Blueprint: harish_chandra.sample_divisibility
-/
theorem IsCompactFamily.sample_divisibility (hD : 0 ∉ D)
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    (hb : ∀ X : g, ∃ Y ∈ b, ∃ Z, X = Y + P.embedding Z)
    (hP : ∀ Y ∈ b, ∃ W, A.j W = Y ∧ ∀ z v, f z (σ z.val (A.j W - e.b (A.r W)) v) = 0)
    (he : ∀ Y ∈ b, ∃ c : ℂ, ∀ v ∈ U, ∀ z,
      f z (σ z.val Y v) = (c + z.val * η Y) • f z v)
    (hU : LinearMap.ker q.toLinearMap ≤ U) :
    ∀ Y ∈ b, ∀ v, sampleValues f (affineSymbol η σ Y v) ∈
      (LinearMap.range (sampleValues f)).map (sampleParameter D) := by
  let R := (LinearMap.range (sampleValues f)).map (sampleParameter D)
  let B := R.comap (sampleValues f)
  have hx (X) : orbitCoordinate P η X 1 = 0 := by
    rw [orbitCoordinate,map_one,Module.End.one_apply,sub_self]
  have hy (X k v) : q.toLinearMap (ρ k (affineSymbol η σ X v)) =
      orbitCoordinate P η X k • q.toLinearMap (ρ k v) :=
    (h.symbol_lift hν hp hk X).value k v
  have hB (X v) (hv : q.toLinearMap v = 0) : affineSymbol η σ X v ∈ B := by
    obtain ⟨Y,hY,Z,rfl⟩ := hb X
    obtain ⟨c,hc⟩ := he Y hY
    change sampleValues f (affineSymbol η σ (Y + P.embedding Z) v) ∈ R
    rw [h.symbol_mod_compact hk,eq_neg_of_add_eq_zero_left
      (h.sample_equation hν hD Y v c (hc v (hU hv)))]
    exact R.neg_mem (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _))
  intro Y hY v
  obtain ⟨W,rfl,hw⟩ := hP Y hY
  exact h.sample_levi hν hp hD W v (fun z ↦ hw z v)
    (quadratic_kernel hx hy h.separates B hB _ (hl (A.r W)) v)

end Langlands.HarishChandra.Parabolic
