import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.InducedRelative

/-! # Ordinary weights at the inducing slope descend to the Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)

open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))
  [Module.Finite ℂ u] [LieModule.IsNilpotent u u]

  {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'} (ho : Opposite A B a)

  [HasCentralRadical ℂ g] (L : IsGradingLine e a ν)

include h hJ hi ho L
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2150000 in
/-- At the inducing slope ordinary weights come from the inducing module.

Blueprint: harish_chandra.full_evaluation
-/
theorem IsCompactFamily.full_evaluation (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    {I : Type*} (Y : I → l)
    (hn : ∀ y X, ∃ W, ⁅e.b (Y y),i X⁆ = i W)
    (hb : ∀ X : g, ∃ y W Z, X = e.b (Y y) + i W + P.embedding Z)
    (hg : ∀ z, IsFinitelyGeneratedLieAction ((σ z).comp i)) (c : I → ℂ)
    (hf : ¬{z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ e.b (Y y))
      (fun y ↦ c y + z * killingForm ℂ g (e.b a) (e.b (Y y)))}.Countable) :
    ∃ f : Module.Dual ℂ E, f ≠ 0 ∧ (∀ v ∈ power (d '' J) 1, f v = 0) ∧
      ∀ y v, f (d (Y y) v) = (c y - (ν 0 (Y y) + halfTrace A.r (A.t (Y y)))) • f v := by
  let η := killingForm ℂ g (e.b a)
  let D := {z : ℂ | IsOrdinaryWeight (σ z) i (fun y ↦ e.b (Y y))
      (fun y ↦ c y + z * η (e.b (Y y)))}
  have hp := ho.parameter (lie_self _) L.slope
  have hc (X) : ⁅e.b a,e.b X⁆ = 0 := by rw [← e.b.map_lie,ho.central,map_zero]
  have := P.finite
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,he⟩ := section_at_identity e.i hτ.1 e.pull e.point e.closed Q.reductive y
    obtain ⟨v,hv⟩ := h.full x hx
    exact ⟨v,by simpa only [map_one,Module.End.one_apply] using (hv 1).trans he⟩
  have hex : ∃ z ∈ D, ∀ f : Module.Dual ℂ V, (∀ X v, f (σ z (i X) v) = 0) →
      (∀ y v, f (σ z (e.b (Y y)) v) = (c y + z * η (e.b (Y y))) • f v) →
      ∀ v, q v = 0 → f v = 0 := by
    by_contra! he
    apply hf
    have hD : (D \ {0}).Countable := by
      refine h.split_evaluation L.affine hp L.compact hJ hi ho hτ ha (L.coordinates ho)
        (fun X ↦ killing_quadratic P (e.b a) ho.semisimple _ (hc X))
        (fun y ↦ e.b (Y y)) (fun y ↦ ⟨A.t (Y y),A.jt _⟩) hn hb
        (fun z _ ↦ hg z) (fun hz ↦ hz.2 rfl) c ?_
      intro z hz
      obtain ⟨f,hu,hy,v,hv,hf⟩ := he z hz.1
      refine ⟨f,⟨v,hv,hf⟩,fun X v _ ↦ hu X v,fun y v _ ↦ hy y v,?_⟩
      intro W hW v
      obtain ⟨X,hX⟩ := ho.radical_in_minimal hi W hW
      rw [← hX,hu]
    exact (hD.union (Set.countable_singleton 0)).mono (fun z hz ↦
      or_iff_not_imp_right.mpr fun hn ↦ ⟨hz,hn⟩)
  obtain ⟨z,⟨f,hf',hu,hy⟩,hk⟩ := hex
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let F := f.comp s
  have hF (v : V) : F (q v) = f v := by
    have he := hk f hu hy (s (q v) - v) (by
      rw [map_sub,sub_eq_zero]
      exact LinearMap.congr_fun hs _)
    rw [map_sub,sub_eq_zero] at he
    exact he
  refine ⟨F,fun h0 ↦ hf' (LinearMap.ext fun v ↦ by rw [← hF v,h0]; rfl),?_,?_⟩
  · intro w hw
    obtain ⟨v,rfl⟩ := hq w
    change v ∈ (power (d '' J) 1).comap q.toLinearMap at hw
    rw [h.ordinary_powers hJ hi hq z] at hw
    rw [hF]
    have hle : power (Set.range ((σ z).comp i)) 1 ≤ LinearMap.ker f := by
      apply power_le
      rintro _ ⟨X,rfl⟩ v _
      exact hu X v
    exact sup_le (show LinearMap.ker q.toLinearMap ≤ LinearMap.ker f from
      fun v hv ↦ hk f hu hy v hv) hle hw
  intro y w
  obtain ⟨v,rfl⟩ := hq w
  have he := hF (σ z (e.b (Y y)) v)
  rw [hy,← A.jt,h.parabolic] at he
  change F (d (A.r (A.t (Y y))) (q v) + (ν z (A.r (A.t (Y y))) +
    halfTrace A.r (A.t (Y y))) • q v) = _ at he
  rw [A.rt,map_add,map_smul,hF,Splitting.affine_character_value L.affine hp] at he
  rw [hF,eq_sub_of_add_eq he,← sub_smul]
  congr 1
  dsimp [η]
  ring

end Langlands.HarishChandra.Parabolic
