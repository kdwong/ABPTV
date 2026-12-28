import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors

/-! # Passage from generators to arbitrary compact types -/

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

set_option maxHeartbeats 650000 in
/-- Regular coefficient values on a generating set at x give regular
values on the entire module, without any bound on the compact types.

Blueprint: harish_chandra.regular_generators
-/
theorem regular_generators (v : V) (f : Dual ℂ V) :
    ∃ c, HasRegularValue R S x (fun z ↦ f (A z v)) c := by
  obtain ⟨U, hU, hv, _, p, hp, hc⟩ := finite_projection hG hr ha v v
  let j := U.toSubmodule.subtype
  let ev := Dual.eval ℂ U.toSubmodule
  let L := fun (a : D × ι) z ↦ ev (p (π z a.1 (u a.2)))
  have hL (a : D × ι) (l : Dual ℂ U.toSubmodule) : (fun z ↦ L a z l) ∈ R :=
    hπ _ _ (l.comp p.toLinearMap)
  have h₀ (l : Dual ℂ U.toSubmodule) (hl : ∀ a, L a x l = 0) : l = 0 := by
    have hv' : Submodule.span ℂ (Set.range fun a : D × ι ↦ π x a.1 (u a.2)) ≤
        LinearMap.ker (l.comp p.toLinearMap) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact hl a
    rw [hgen] at hv'
    refine LinearMap.ext fun y ↦ ?_
    have hy : l (p y.val) = 0 := hv' (Submodule.mem_top (x := y.val))
    rw [hp y] at hy
    exact hy
  let g := f.comp (j.comp p.toLinearMap)
  let b := fun (a : D × ι) z ↦ g (σ z a.1 (A z (u a.2)))
  have hb (a : D × ι) : ∃ c, HasRegularValue R S x (b a) c := by
    obtain ⟨W, hW, hw⟩ := finite_images hG ha hr (u a.2)
    have hW' : ∃ T : Submodule ℂ V, Module.Finite ℂ T ∧ ∀ z, A z (u a.2) ∈ T :=
      ⟨W, hW, fun z ↦ hw (A z)⟩
    obtain ⟨w, hw'⟩ := regular_vector (fun z ↦ A z (u a.2)) hW' (hreg a.2)
    exact ⟨_, regular_pairing (fun z ↦ A z (u a.2)) (fun z ↦ g.comp (σ z a.1)) w
      (g.comp (σ x a.1)) hW' hw' (fun y ↦ HasRegularValue.of_mem (hσ a.1 y g))⟩
  let l := fun z ↦ f.comp ((A z).toLinearMap.comp j)
  have he (z) (hz : z ∈ S) (a : D × ι) : L a z (l z) = b a z := by
    change f (A z (p (π z a.1 (u a.2))).val) = f (p (σ z a.1 (A z (u a.2)))).val
    rw [hc, hA z hz]
  exact regular_system R S x L hL h₀ b hb l he (ev ⟨v, hv⟩)

end Langlands.HarishChandra
