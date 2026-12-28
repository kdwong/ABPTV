import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.TruncationOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite length from bounded exponents and first coinvariants -/

noncomputable section

open LieAlgebra Module Polynomial Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {a : Submodule ℂ g} {H : g} {B : Finset g}
  {b c : ℝ} (hI : Osborne.IsIwasawa P i a H B)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  (hb : HasBoundedExponents ρ σ i H b c)
  (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
  (hf : Module.Finite ℂ (V ⧸ power (Set.range (σ.comp i)) 1))

include hI hb h ha hf

/-- A strictly increasing integer bounded by the dimension of the truncation.

Blueprint: harish_chandra.truncation_length
-/
theorem HasBoundedExponents.truncation_rank {d : ℕ} (hd : c < b + d) :
    ∃ r : Subrepresentation (joint ρ σ) → ℕ, StrictMono r ∧
      ∀ U, r U ≤ finrank ℂ (V ⧸ power (σ '' (B : Set g)) d) := by
  rw [hI.powers σ] at hf
  let N := σ '' (B : Set g)
  have : Module.Finite ℂ (Submodule.span ℂ N) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span ((Finset.finite_toSet B).image σ))
  have : Module.Finite ℂ (V ⧸ power N d) :=
    Submodule.finite_dualAnnihilator_iff.mp (finite_torsion N d)
  let F := fun U : Subrepresentation (joint ρ σ) ↦ U.toSubmodule.map (power N d).mkQ
  refine ⟨fun U ↦ finrank ℂ (F U),?_,fun U ↦ (F U).finrank_le⟩
  exact fun _ _ hlt ↦ Submodule.finrank_lt_finrank_of_lt
    (hb.truncation_strict hI h ha hd hlt)

/-- Both chain conditions follow from the strict rank function.

Blueprint: harish_chandra.truncation_length
-/
theorem HasBoundedExponents.finite_length :
    WellFounded ((· > ·) : Subrepresentation (joint ρ σ) → _ → Prop) ∧
      WellFounded ((· < ·) : Subrepresentation (joint ρ σ) → _ → Prop) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (c-b)
  obtain ⟨r,hr,hm⟩ := hb.truncation_rank hI h ha hf (d := d) (by linarith)
  let m := finrank ℂ (V ⧸ power (σ '' (B : Set g)) d)
  refine ⟨Subrelation.wf (fun {x y} hxy ↦ show m - r x < m - r y from ?_)
    (measure fun U ↦ m - r U).wf,
    Subrelation.wf (fun {_ _} hxy ↦ hr hxy) (measure r).wf⟩
  have hh : r y < r x := hr hxy
  have h₁ : r x ≤ m := hm x
  omega

end Langlands.HarishChandra.Jacquet
