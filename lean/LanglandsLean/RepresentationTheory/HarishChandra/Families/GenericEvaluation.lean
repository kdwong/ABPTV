import LanglandsLean.RepresentationTheory.HarishChandra.Families.EvaluationSlope
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeRelative
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.Families.FactorSections

/-! # Generic exclusion of relative forms with the evaluation slope -/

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
  [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {b : Set g} {D : Set ℂ}

include h hν hp hk hJ hi

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A fixed affine eigenvalue with evaluation slope occurs on the kernel
at only countably many parameters, provided the radical equations hold on all sections.

Blueprint: harish_chandra.generic_evaluation
-/
theorem IsCompactFamily.generic_evaluation (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    (hb : ∀ X : g, ∃ Y ∈ b, ∃ Z, X = Y + P.embedding Z)
    (hbi : ∀ Y ∈ b, ∀ X, ∃ Z, i Z = ⁅Y,i X⁆) (hP : ∀ Y ∈ b, ∃ W, A.j W = Y)
    (hqrad : ∀ z ∈ D, ∀ W ∈ A.r.ker, ∀ v, q (σ z (A.j W) v) = 0)
    (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i)) (hD : 0 ∉ D)
    (c : g → ℂ)
    (hf : ∀ z ∈ D, ∃ f : Module.Dual ℂ V, (∃ v, q v = 0 ∧ f v ≠ 0) ∧
      (∀ Y ∈ b, ∀ v, q v = 0 → f (σ z Y v) = (c Y + z * η Y) • f v) ∧
      (∀ X, ∀ v, q v = 0 → f (σ z (i X) v) = 0) ∧
      ∀ W ∈ A.r.ker, ∀ v, f (σ z (A.j W) v) = 0) :
    D.Countable := by
  have hon : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,he⟩ := section_at_identity e.i hτ.1 e.pull e.point e.closed Q.reductive y
    obtain ⟨v,hv⟩ := h.full x hx
    exact ⟨v, by simpa only [map_one,Module.End.one_apply] using (hv 1).trans he⟩
  by_contra hnc
  let U := LinearMap.ker q.toLinearMap
  let F := fun z (j : ℕ) ↦ ∀ f : Module.Dual ℂ V,
    (∀ Y, ∀ v ∈ U, f (σ z (i Y) v) = 0) → ∀ v ∈ U,
      v ∈ power (Set.range ((σ z).comp i)) (j+1) → f v = 0
  obtain ⟨j,hj⟩ := uncountable_choice hnc F (fun z hz ↦
    relative_order (U := U) ((σ z).comp i) (hg z hz) (h.minimal_kernel hi z))
  let D' := {z ∈ D | F z j}
  change ¬D'.Countable at hj
  have hn : D'.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h₀ ↦
    hj (h₀.symm ▸ Set.countable_empty))
  obtain ⟨z₀,h₀⟩ := hn
  let B := fun k ↦ (power (d '' J) k).comap q.toLinearMap
  have hpow (k) : B k = U ⊔ power (Set.range ((σ z₀).comp i)) k :=
    h.ordinary_powers hJ hi hon z₀ k
  have ht := finite_truncation _ (hg z₀ h₀.1) (j+1)
  have ht' : Module.Finite ℂ (V ⧸ B (j+1)) := by
    rw [hpow]
    exact Module.Finite.of_surjective (Submodule.factor (show power (Set.range ((σ z₀).comp i)) (j+1) ≤ U ⊔ _ from le_sup_right))
      (Submodule.factor_surjective le_sup_right)
  obtain ⟨S,hS,hs⟩ := finite_complement (B (j+1))
  choose f hf' he hn hr using (fun z : D' ↦ hf z.val z.property.1)
  have h₁ (z : D') := h.normalize_relative (c := fun Y ↦ c Y + z.val * η Y) hJ hi hon hbi hP (hf' z) (he z) (hn z) (hr z)
      (hqrad z.val z.property.1) (z.property.2 (f z) (hn z)) hs
  choose φ hφ hφS he hX hr using h₁
  refine hj (h.evaluation_slope (f := φ) (U := B (j+1)) (U' := B j) (S := S)
    (J := J) hν hp hk hτ ha hm hl (fun h' ↦ hD h'.1) hφ hb ?_ ?_
    (by rw [hpow]; exact le_sup_left) hs.sup_eq_top
    (fun v hv z ↦ hφS z v hv) ?_ (fun X hX' v hv z ↦ hX z X hX' v hv) ?_)
  · intro Y hY
    obtain ⟨W,hW⟩ := hP Y hY
    refine ⟨W,hW,fun z v ↦ ?_⟩
    rw [← A.jt,← map_sub]
    exact hr z _ (LieHom.mem_ker.mpr (by rw [map_sub,A.rt,sub_self])) v
  · exact fun Y hY ↦ ⟨c Y,fun v hv z ↦ he z Y hY v hv⟩
  · intro X hX'
    obtain ⟨Z,t,ht,hZ⟩ := hJ X hX'
    have hz (z) : ν z X = 0 := by
      have hz := lieCharacter_apply_lie (ν z) Z X
      rw [hZ,map_smul,smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left ht
    rw [← A.jt,hp,A.rt,hz,hz,sub_self]
  · intro L hL hL' hSL
    exact top_unique (hs.sup_eq_top ▸
      (sup_le (h.power_generators hJ hon j hL hL') hSL : B (j+1) ⊔ S ≤ L))

end Langlands.HarishChandra.Parabolic
