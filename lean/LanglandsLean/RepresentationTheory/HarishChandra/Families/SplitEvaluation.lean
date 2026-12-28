import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ExactRadical
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericEvaluation

/-! # Generic exclusion on the evaluation kernel at the inducing weight -/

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
  {D : Set ℂ}

  {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'} (ho : Opposite A B a)

include hν hp in
/-- The value of an affine character on a Levi element.

Blueprint: harish_chandra.split_evaluation
-/
theorem Splitting.affine_character_value (z : ℂ) (Y : l) :
    ν z Y = ν 0 Y + z * η (e.b Y) := by
  obtain ⟨f,hf⟩ := hν Y
  rw [← A.jt,hp,A.rt,hf]
  have he : z * f 1 = f z := by
    rw [← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rw [he,← hf]
  abel

include h hν hp hk hJ hi ho

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1850000 in
/-- A fixed split weight with evaluation slope and the full radical equation.

Blueprint: harish_chandra.split_evaluation
-/
theorem IsCompactFamily.split_evaluation (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    {I : Type*} (Z : I → g)
    (hZ : ∀ y, ∃ Y, A.j Y = Z y)
    (hn : ∀ y X, ∃ Y, ⁅Z y,i X⁆ = i Y)
    (hb : ∀ X : g, ∃ y Y W, X = Z y + i Y + P.embedding W)
    (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i)) (hD : 0 ∉ D)
    (c : I → ℂ) (hf : ∀ z ∈ D, ∃ f : Module.Dual ℂ V, (∃ v, q v = 0 ∧ f v ≠ 0) ∧
      (∀ X v, q v = 0 → f (σ z (i X) v) = 0) ∧
      (∀ y v, q v = 0 → f (σ z (Z y) v) = (c y + z * η (Z y)) • f v) ∧
      ∀ W ∈ A.r.ker, ∀ v, f (σ z (A.j W) v) = 0) :
    D.Countable := by
  classical
  let b : Set g := {Y | ∃ y X, Y = Z y + i X}
  have hY (Y : g) : ∃ r : ℂ, Y ∈ b → ∃ y X, Y = Z y + i X ∧ r = c y := by
    by_cases hy : Y ∈ b
    · obtain ⟨y,X,h⟩ := hy
      exact ⟨c y,fun _ ↦ ⟨y,X,h,rfl⟩⟩
    exact ⟨0,fun h ↦ (hy h).elim⟩
  choose r hr using hY
  refine h.generic_evaluation (b := b) hν hp hk hJ hi hτ ha hm hl ?_ ?_ ?_ ?_ hg hD r ?_
  · intro X
    obtain ⟨y,Y,W,he⟩ := hb X
    exact ⟨_,⟨y,Y,rfl⟩,W,he⟩
  · rintro _ ⟨y,X,rfl⟩ W
    obtain ⟨Y,hY⟩ := hn y W
    exact ⟨Y + ⁅X,W⁆,by rw [add_lie,hY,map_add,i.map_lie]⟩
  · rintro _ ⟨y,X,rfl⟩
    obtain ⟨U,hU⟩ := hZ y
    obtain ⟨V,hV⟩ := (Splitting.minimal_directions hi).1 X
    exact ⟨U + V,by rw [map_add,hU,hV]⟩
  · intro z _ W hW v
    rw [h.parabolic]
    exact ho.symm.radical_zero (ν z) d ⟨W,hW⟩ _
  intro z hz
  obtain ⟨f,hf',hu,he,hrad⟩ := hf z hz
  refine ⟨f,hf',fun Y hY v hv ↦ ?_,hu,hrad⟩
  obtain ⟨y,X,hX,hc⟩ := hr Y hY
  rw [hc,hX,map_add,LinearMap.add_apply,map_add,he y v hv,hu X v hv,add_zero,
    map_add,Splitting.minimal_slope hp hJ hi,add_zero]

set_option maxHeartbeats 1650000 in
/-- The equality case for the relative exponent is countable.

Blueprint: harish_chandra.split_evaluation
-/
theorem IsCompactFamily.relative_evaluation (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    {I : Type*} (Z : I → g)
    (hZ : ∀ y, ∃ Y, A.j Y = Z y)
    (hn : ∀ y X, ∃ Y, ⁅Z y,i X⁆ = i Y)
    (hb : ∀ X : g, ∃ y Y W, X = Z y + i Y + P.embedding W)
    (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i)) (hD : 0 ∉ D)
    {ω : ℂ} (hω : ∀ v, d a v = ω • v)
    (x : I) (hx : Z x = e.b a) (c : I → ℂ) (hc : c x = ν 0 a + halfTrace A.r (A.t a) + ω) :
    {z ∈ D | ∃ f : Module.Dual ℂ V, (∃ v, q v = 0 ∧ f v ≠ 0) ∧
      (∀ X v, q v = 0 → f (σ z (i X) v) = 0) ∧
      (∀ y v, q v = 0 → f (σ z (Z y) v) = (c y + z * η (Z y)) • f v)}.Countable := by
  refine h.split_evaluation hν hp hk hJ hi ho hτ ha hm hl Z hZ hn hb
    (fun z hz ↦ hg z hz.1) (fun hz ↦ hD hz.1) c ?_
  intro z hz
  obtain ⟨f,hf,hu,he⟩ := hz.2
  refine ⟨f,hf,hu,he,h.exact_radical hi ho hω z f ?_ hu⟩
  intro v hv
  have hx' := he x v hv
  rw [hx,hc] at hx'
  rw [hx',Splitting.affine_character_value hν hp z a]
  congr 1
  ring

end Langlands.HarishChandra.Parabolic
