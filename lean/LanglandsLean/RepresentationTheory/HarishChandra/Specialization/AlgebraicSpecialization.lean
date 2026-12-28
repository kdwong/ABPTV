import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SpecializedMap

/-! # Algebraic specialization of intertwiners -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V Ω D ι : Type*} [Group K] [Monoid D]
  [AddCommGroup V] [Module ℂ V] {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} (hG : G.IsReductive) (hr : G.IsRational ρ)
  (ha : G.FiniteMultiplicities ρ)
  (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
  (π σ : Ω → Representation ℂ D V)
  (hπ : ∀ d v (f : Dual ℂ V), (fun z ↦ f (π z d v)) ∈ R)
  (hσ : ∀ d v (f : Dual ℂ V), (fun z ↦ f (σ z d v)) ∈ R)
  (A : Ω → ρ.IntertwiningMap ρ)
  (hA : ∀ z ∈ S, ∀ d v, A z (π z d v) = σ z d (A z v))
  (u : ι → V) (hgen : Submodule.span ℂ (Set.range fun a : D × ι ↦ π x a.1 (u a.2)) = ⊤)
  (hreg : ∀ i (f : Dual ℂ V), ∃ c, HasRegularValue R S x (fun z ↦ f (A z (u i))) c)

include hG hr ha hπ hσ hA hgen hreg

set_option maxHeartbeats 450000 in
/-- The regular value on a generating set uniquely determines a simultaneous
intertwiner at the specialization point.

Blueprint: harish_chandra.algebraic_specialization
-/
theorem algebraic_specialization
    (hd : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0)
    (hu : ∀ d v, ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, π z d v ∈ U) :
    ∃! B : (π x).IntertwiningMap (σ x),
      (∀ v (f : Dual ℂ V), HasRegularValue R S x (fun z ↦ f (A z v)) (f (B v))) ∧
      (∀ i (f : Dual ℂ V) c, HasRegularValue R S x (fun z ↦ f (A z (u i))) c →
        c ≠ 0 → B ≠ 0) := by
  have hfin (v : V) : ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, A z v ∈ U := by
    obtain ⟨U,hU,hm⟩ := finite_images hG ha hr v
    exact ⟨U, hU, fun z ↦ hm (A z)⟩
  obtain ⟨B, hB, huniq⟩ := specialize_map hd (fun z ↦ (A z).toLinearMap) hfin
    (regular_generators hG hr ha R S x π σ hπ hσ A hA u hgen hreg)
  let T : (π x).IntertwiningMap (σ x) := ⟨B, fun d ↦ LinearMap.ext
    (specialize_relation hd (fun z ↦ (A z).toLinearMap) hfin hB (fun z ↦ π z d)
      (fun z ↦ σ z d) (hu d) (hπ d) (hσ d) (fun z hz ↦ hA z hz d))⟩
  refine ⟨T, ⟨hB, ?_⟩, fun C hC ↦ ?_⟩
  · intro i f c hc hn hT
    have he : f (T (u i)) = c := (hB (u i) f).unique hc hd
    rw [hT] at he
    exact hn (he.symm.trans (map_zero f))
  · have eq := huniq C.toLinearMap hC.1
    exact DFunLike.ext _ _ fun v ↦ LinearMap.congr_fun eq v

end Langlands.HarishChandra
