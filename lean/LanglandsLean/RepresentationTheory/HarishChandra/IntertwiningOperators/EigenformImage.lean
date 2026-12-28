import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPullback
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetComparison

/-! # A map detected by pullback generates the whole intertwining line -/

noncomputable section

open Representation

namespace Langlands.HarishChandra.Jacquet

variable {D V W : Type*} [Monoid D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ D V} {τ : Representation ℂ D W}

/-- A nontrivial space of eigenforms detects the simple image.

Blueprint: harish_chandra.eigenform_image
-/
theorem eigenform_image (T : π.IntertwiningMap τ)
    (hk : IsGreatest {C : Subrepresentation π | C ≠ ⊤} (T.ker _ _))
    (hl : ∀ U : π.IntertwiningMap τ, ∃! c : ℂ, U = c • T)
    {N : Set D} {u : D} {χ : ℂ} (he : eigenforms τ N u χ ≠ ⊥)
    (U : π.IntertwiningMap τ)
    (hu : Set.InjOn U.toLinearMap.dualMap (eigenforms τ N u χ : Set _)) :
    U ≠ 0 ∧ IsGreatest {C : Subrepresentation π | C ≠ ⊤} (U.ker _ _) ∧
    (U.range _ _).toRepresentation.IsIrreducible ∧
    ∀ A : π.IntertwiningMap τ, ∃! c : ℂ, A = c • U := by
  have hn := ne_zero_of_pullback U hu he
  have hk' : IsGreatest {C : Subrepresentation π | C ≠ ⊤} (U.ker _ _) := by
    rw [(equal_range_of_scalar hn (hl U)).1]
    exact hk
  refine ⟨hn,hk',irreducible_range U hk',fun A ↦ ?_⟩
  obtain ⟨c,hc,_⟩ := hl U
  have hc' : c ≠ 0 := fun hz ↦ hn (by rw [hc, hz, zero_smul])
  obtain ⟨d,hd,hd'⟩ := hl A
  refine ⟨d/c, ?_, fun r hr ↦ ?_⟩
  · change A = (d/c) • U
    rw [hc, smul_smul, div_mul_cancel₀ _ hc', ← hd]
  change A = r • U at hr
  rw [hc, smul_smul] at hr
  exact (eq_div_iff hc').mpr (hd' _ hr)

end Langlands.HarishChandra.Jacquet
