import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSpectralDetection
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CoefficientAverage

/-! # Finite testing of all scalar submodules in a compact Casimir interval -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Z₀" => (fun i ↦ σ (P.embedding (z i)))
local notation "C₀" => laplacian Z₀

set_option maxHeartbeats 1900000 in
/-- It suffices to approximate each coordinate of the separating evaluation.

Blueprint: harish_chandra.compact_spectral_test
-/
theorem compact_spectral_test (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ) (b : ℝ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] (q : V →ₗ[ℂ] E) (hq : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (ha : ∀ ℓ : Dual ℂ V, ∃ f ∈ (finitePart ρ.dual).toSubmodule,
      ∀ (W : Subrepresentation ρ) [Module.Finite ℂ W.toSubmodule],
        ∀ c : ℝ, c ≤ b → (∀ w ∈ W, C₀ w = (c : ℂ) • w) →
          (∀ w ∈ W, f w = 0) → ∀ w ∈ W, ℓ w = 0) :
    Module.Finite ℂ (sublevel Z₀ b) := by
  let d := Module.finBasis ℂ E
  choose f hf he using fun i ↦ ha ((d.coord i).comp q)
  change ∀ i, ∃ T : Subrepresentation ρ.dual, f i ∈ T ∧ Module.Finite ℂ T.toSubmodule at hf
  choose U hu hfin using hf
  let L := ⨆ i, (U i).toSubmodule
  have hl (k) : L ≤ L.comap (ρ.dual k) := by
    refine iSup_le fun i v hv ↦ ?_
    exact (le_iSup (fun i ↦ (U i).toSubmodule) i) ((U i).apply_mem_toSubmodule k hv)
  let T : Subrepresentation ρ.dual := ⟨L,fun k _ hx ↦ hl k hx⟩
  have : Module.Finite ℂ T.toSubmodule := by change Module.Finite ℂ L; unfold L; infer_instance
  refine finite_spectral_detection hz h b T ?_
  intro W hW c hc hw ht w hw'
  apply hq
  intro k
  apply d.repr.injective
  rw [map_zero]
  ext i
  exact he i W c hc hw (ht _ ((le_iSup (fun i ↦ (U i).toSubmodule) i) (hu i))) _
    (W.apply_mem_toSubmodule k hw')

end Langlands.HarishChandra.Casimir
