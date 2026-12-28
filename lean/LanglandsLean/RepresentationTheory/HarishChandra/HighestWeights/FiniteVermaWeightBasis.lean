import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaPBWWeights
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.NegativeRootPBWBasis
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanWeightBasis
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# Weights of a finite Verma quotient

The negative-root words supply a weight basis. When the inducing
vector survives in the quotient, the inducing weight occurs.
-/

noncomputable section

open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The weights of a finite Verma quotient differ from its inducing
weight by sums of negative roots. If its highest vector survives,
the inducing weight occurs in the weight basis.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_finite_verma_quotient_weight_basis
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hhb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (χ : Module.Dual ℂ h) (hχ : ∀ Y : h, d (h.inclusion hhb Y) 1 = χ Y)
    (N : Submodule U (compactLieInducedModule b d))
    (hfin : Module.Finite ℂ (compactLieInducedModule b d ⧸ N))
    (hv : N.mkQ (compactLieInducedGenerator b d 1) ≠ 0) :
    let V := compactLieInducedModule b d ⧸ N
    ∃ (I : Type u) (_ : Fintype I) (B : Module.Basis I ℂ V) (weights : I → Module.Dual ℂ h),
      (∀ i (Y : h), ι (Y : g) • B i = weights i Y • B i) ∧
      (∀ i, ∃ xs : List h.root, (∀ a ∈ xs, (a.1 H).re < 0) ∧
        weights i = χ + (xs.map fun a ↦ (a.1 : Module.Dual ℂ h)).sum) ∧
      ∃ i, weights i = χ := by
  classical
  intro V
  let : Module.Finite ℂ V := hfin
  let : LieRingModule g V := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule ℂ g V
  let : LieModule ℂ g V := TauCeti.UniversalEnvelopingAlgebra.asLieModule ℂ g V
  obtain ⟨r, bp, α, hneg, hα⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let bb := Module.finBasis ℂ b
  let v : V := N.mkQ (compactLieInducedGenerator b d 1)
  let word (xs : List (Fin r)) : V := pbwMonomial ℂ g (fun i ↦ (bp i : g)) xs • v
  obtain ⟨hspan, hword⟩ := span_lieInduced_quotient_root_words h b hhb d χ hχ _ hc bp bb α hα N
  have hroot (i : Fin r) : ∃ a : h.root, (a.1 : Module.Dual ℂ h) = α i := by
    have hi : α i ≠ 0 := by
      intro he
      have hn := hneg i
      rw [he, LinearMap.zero_apply, Complex.zero_re] at hn
      exact (lt_irrefl 0) hn
    have hne : (bp i : g) ≠ 0 := fun he ↦ bp.ne_zero i (Subtype.ext he)
    exact exists_root_of_nonzero_root_eigenvector h (α i) hi (bp i : g) hne (hα i)
  choose a ha using hroot
  have haH (i : Fin r) : ((a i).1 H).re < 0 := by
    change (((a i).1 : Module.Dual ℂ h) H).re < 0
    rw [ha]
    exact hneg i
  obtain ⟨I, inst, B, words, hB⟩ := exists_basis_subfamily_of_finite_of_span_eq_top word hspan
  letI : Fintype I := inst
  let weights (i : I) : Module.Dual ℂ h := χ + ((words i).map α).sum
  have hweights (i : I) (Y : h) : weights i Y = χ Y + ((words i).map fun j ↦ α j Y).sum := by
    change χ Y + (((words i).map α).sum) Y = _
    congr 1
    change (LinearMap.applyₗ Y : Module.Dual ℂ h →ₗ[ℂ] ℂ) (((words i).map α).sum) = _
    rw [map_list_sum, List.map_map]
    rfl
  have he (i : I) (Y : h) : ι (Y : g) • B i = weights i Y • B i := by
    rw [hB i, hweights]
    exact hword (words i) Y
  refine ⟨I, inst, B, weights, he, ?_, ?_⟩
  · intro i
    refine ⟨(words i).map a, ?_, ?_⟩
    · intro β hβ
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hβ
      exact haH j
    · change χ + ((words i).map α).sum = _
      rw [List.map_map]
      simp only [Function.comp_def, ha]
  · have hwt (Y : h) : ⁅(Y : g), v⁆ = χ Y • v := by
      change ι (Y : g) • v = _
      simpa only [pbwMonomial_nil, one_smul, List.map_nil, List.sum_nil, add_zero] using hword [] Y
    exact exists_cartan_weight_basis_index_of_nonzero_weight_vector h B weights he χ v hv hwt

end Langlands.RealCoveringGroups
