import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SampleDivisibility
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeTorsion

/-! # Countability at the evaluation slope -/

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

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The normalized relative forms can occur at only countably many parameters.

Blueprint: harish_chandra.evaluation_slope
-/
theorem IsCompactFamily.evaluation_slope [Module.Finite ℂ S] (hτ : IsGKModule Q τ d)
    [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
    (hm : ∀ f, P.group.Regular f → (∀ a k, f (e.i a * k) = f k) →
      f ∈ Algebra.adjoin ℂ (Set.range (orbitCoordinate P η)))
    (hl : let F := orbitCoordinate P η
          ∀ Y, F (e.b Y) ∈ Submodule.span ℂ
            {g | ∃ X Z, ∃ a ∈ Algebra.adjoin ℂ (Set.range F), g = F X * (F Z * a)})
    (hD : 0 ∉ D) (hf : ∀ z, f z ≠ 0)
    (hb : ∀ X : g, ∃ Y ∈ b, ∃ Z, X = Y + P.embedding Z)
    (hP : ∀ Y ∈ b, ∃ W, A.j W = Y ∧ ∀ z v, f z (σ z.val (A.j W - e.b (A.r W)) v) = 0)
    (he : ∀ Y ∈ b, ∃ c : ℂ, ∀ v ∈ U, ∀ z,
      f z (σ z.val Y v) = (c + z.val * η Y) • f z v)
    (hU : LinearMap.ker q.toLinearMap ≤ U)
    (hS : U ⊔ S = ⊤) (hφ : ∀ v ∈ S, ∀ z, f z v = 0)
    {J : Set l} (hJ : ∀ X ∈ J, η (e.b X) = 0)
    (hj : ∀ X ∈ J, ∀ v ∈ U', ∀ z, f z (σ z.val (e.b X) v) = 0)
    (hs : ∀ B : Submodule ℂ V, LinearMap.ker q.toLinearMap ≤ B →
      (∀ X ∈ J, ∀ v ∈ U', σ 0 (e.b X) v ∈ B) → S ≤ B → B = ⊤) :
    D.Countable := by
  have hon : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,he⟩ := section_at_identity e.i hτ.1 e.pull e.point e.closed Q.reductive y
    obtain ⟨v,hv⟩ := h.full x hx
    exact ⟨v, by simpa only [map_one,Module.End.one_apply] using (hv 1).trans he⟩
  have : Nontrivial E := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (H ⊕ l))) (joint τ d).asModule
  have : Nontrivial V := hon.nontrivial
  obtain ⟨s,hs',hspan⟩ := h.countable hτ 0
  have hL := h.sample_divisibility hν hp hk hD hl hb hP he hU
  refine sampleValues.countable hs' hspan hf (fun v ↦
    h.relative_torsion (U' := U') hν hp hk ha hm hl (sampleSections.parameter f)
      (sampleParameter.injective hD) (sampleSections.constant f) hb hS
      (fun u hu ↦ funext (hφ u hu)) hL ?_ hon hU ?_ ?_ hs v)
  · intro Y hY
    obtain ⟨c,hc⟩ := he Y hY
    exact ⟨c,fun u hu ↦ h.sample_equation hν hD Y u c (hc u hu)⟩
  · intro Y hY
    obtain ⟨W,hw,_⟩ := hP Y hY
    exact ⟨W,hw⟩
  intro Y hY u hu
  have hh := h.sample_equation (η := η) (f := f) hν hD (e.b Y) u 0
    (fun z ↦ by rw [hj Y hY u hu z,hJ Y hY,mul_zero,add_zero,zero_smul])
  simpa only [zero_smul,sub_zero] using hh

end Langlands.HarishChandra.Parabolic
