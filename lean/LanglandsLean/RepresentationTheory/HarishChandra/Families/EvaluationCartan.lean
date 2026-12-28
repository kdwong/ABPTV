import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ExactRadical
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RefinedOrdinary

/-! # An affine Cartan weight through evaluation -/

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

open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))

variable {s I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {Δ : t} {Z : I → t}
  (hr : IsCartanRefinement j t Δ i Z)
  (ht : ∀ X : t, ∃ Y, A.j Y = j X)
  (hn : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X)

set_option backward.isDefEq.respectTransparency false

include hp ht hn in
/-- The character slope vanishes on the positive algebra of a compatible Cartan.

Blueprint: harish_chandra.evaluation_cartan
-/
theorem Splitting.positive_slope (Y : positiveRootSubalgebra t Δ) : η (j Y) = 0 := by
  refine positive_tests t Δ (η.comp j.toLinearMap) (fun X c hc he ↦ ?_) Y
  obtain ⟨W,hW⟩ := ht Δ
  obtain ⟨U,hU⟩ := hn X
  have h₀ : η ⁅A.j W,A.j U⁆ = 0 := by
    rw [← A.j.map_lie,hp,A.r.map_lie,lieCharacter_apply_lie,lieCharacter_apply_lie,sub_zero]
  rw [hW,hU,← j.map_lie,he,map_smul,map_smul,smul_eq_mul] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (fun e ↦ by
    rw [e,Complex.zero_re] at hc
    exact (lt_irrefl _ hc))

include h hν hp

/-- The difference of two parabolic actions modulo the evaluation kernel.

Blueprint: harish_chandra.evaluation_cartan
-/
theorem IsCompactFamily.evaluation_difference
    (f : Module.Dual ℂ V) (hf : ∀ v, q v = 0 → f v = 0)
    (z : ℂ) (X : g) (hX : ∃ W, A.j W = X) (v : V) :
    f (σ z X v) = f (σ 0 X v) + (z * η X) • f v := by
  obtain ⟨Y,rfl⟩ := hX
  have he : ν z (A.r Y) = ν 0 (A.r Y) + z * η (A.j Y) := by
    obtain ⟨b,hb⟩ := hν (A.r Y)
    have ht : z * b 1 = b z := by
      rw [← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
    rw [hp,hb,ht,← hb]
    abel
  have hz : q (σ z (A.j Y) v - (σ 0 (A.j Y) v + (z * η (A.j Y)) • v)) = 0 := by
    rw [map_sub,map_add,map_smul,h.parabolic,h.parabolic]
    change d (A.r Y) (q v) + (ν z (A.r Y) + halfTrace A.r Y) • q v -
      (d (A.r Y) (q v) + (ν 0 (A.r Y) + halfTrace A.r Y) • q v +
        (z * η (A.j Y)) • q v) = 0
    rw [he,add_right_comm (ν 0 (A.r Y)),add_smul (ν 0 (A.r Y) + halfTrace A.r Y),
      ← add_assoc,sub_self]
  have hh := hf _ hz
  rwa [map_sub,map_add,map_smul,sub_eq_zero] at hh

include hJ hi hr ht hn in
set_option maxHeartbeats 1850000 in
/-- One ordinary Cartan form through evaluation works at every parameter.

Blueprint: harish_chandra.evaluation_cartan
-/
theorem IsCompactFamily.evaluation_cartan
    (hs : Function.Surjective q) (hM : power (d '' J) 1 ≠ ⊤)
    (hg : IsFinitelyGeneratedLieAction ((σ 0).comp i)) :
    ∃ (ψ : Module.Dual ℂ t) (f : Module.Dual ℂ V), f ≠ 0 ∧
      (∀ v, q v = 0 → f v = 0) ∧ ∀ z,
      (∀ X : positiveRootSubalgebra t Δ, ∀ v, f (σ z (j X) v) = 0) ∧
      ∀ X : t, ∀ v, f (σ z (j X) v) = (ψ X + z * η (j X)) • f v := by
  let N := (power (d '' J) 1).comap q.toLinearMap
  have hN : N ≠ ⊤ := by
    intro he
    apply hM
    refine top_unique fun y _ ↦ ?_
    obtain ⟨v,rfl⟩ := hs y
    exact (show v ∈ N from he.symm ▸ Submodule.mem_top)
  have h₀ : N.dualAnnihilator ≠ ⊥ := mt Submodule.dualAnnihilator_eq_bot_iff.mp hN
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
  have hfN := (N.mem_dualAnnihilator f).mp hf
  let L := LinearMap.ker q.toLinearMap
  have hL (X : g) (hX : ∃ Y, A.j Y = X) : L ≤ L.comap (σ 0 X) := by
    obtain ⟨Y,rfl⟩ := hX
    intro v hv
    change q v = 0 at hv
    change q (σ 0 (A.j Y) v) = 0
    rw [h.parabolic,hv,map_zero]
  have hpow : N = L ⊔ power (Set.range ((σ 0).comp i)) 1 :=
    h.ordinary_powers hJ hi hs 0 1
  have hfu (Y v) : f (σ 0 (i Y) v) = 0 := by
    apply hfN
    rw [hpow]
    exact Submodule.mem_sup_right (apply_mem (Set.mem_range_self (f := (σ 0).comp i) Y)
      (show v ∈ power (Set.range ((σ 0).comp i)) 0 from Submodule.mem_top))
  obtain ⟨g,χ,hg',hker,hgN,hχ,_⟩ := hr.refine_ordinary (Empty.elim : Empty → I) (fun _ ↦ 0)
    (σ 0) hg L (fun X ↦ hL _ (ht X)) (fun X ↦ hL _ (hn X)) f hf'
    (fun v hv ↦ hfN v (hpow.symm ▸ Submodule.mem_sup_left hv)) hfu (fun x ↦ x.elim)
  refine ⟨χ.toLinearMap,g,hg',hker,fun z ↦ ⟨fun X v ↦ ?_,fun X v ↦ ?_⟩⟩
  · rw [h.evaluation_difference hν hp g hker z _ (hn X),hgN,
      Splitting.positive_slope hp ht hn X,mul_zero,zero_smul,add_zero]
  rw [h.evaluation_difference hν hp g hker z _ (ht X),hχ,add_smul]
  rfl

end Langlands.HarishChandra.Parabolic
