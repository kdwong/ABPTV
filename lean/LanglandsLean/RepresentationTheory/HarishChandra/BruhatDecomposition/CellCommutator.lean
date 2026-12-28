import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellAction
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.InverseCommutator

/-! # The contribution of inverse powers on a Bruhat cell -/

noncomputable section

open scoped Classical
open Module

namespace Langlands.RealCoveringGroups.Bruhat

variable {S : Type*} [Fintype S] {R : S → Type*} [∀ i, Ring (R i)] [∀ i, Algebra ℂ (R i)]
  {U : Type*} [Ring U] [Algebra ℂ U]
  {F V : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]

variable {B : End ℂ V} {C : End ℂ F} {T : Submodule ℂ F} {L : Submodule ℂ V}
  {c : ℂ} {H : ∀ i, R i} {h : U} {J : MultilinearMap ℂ R (U →ₗ[ℂ] F →ₗ[ℂ] V)}
  {u : U} {a : S → ℂ} {b : ℂ}

/-- Weight of the image of a decomposable homogeneous tensor.

Blueprint: unitary_shimura.cell_commutator
-/
theorem IsCellMap.weight (hJ : IsCellMap B C T L c H h J) {z : ∀ i, R i}
    (hz : ∀ i, H i * z i - z i * H i = a i • z i) (hu : h * u - u * h = b • u)
    (f : F) (hf : f ∈ T) :
    B (J z u f) - J z u (C f) - (c + b + ∑ i, a i) • J z u f ∈ L := by
  have hs (i) : J (Function.update z i (H i * z i - z i * H i)) u f = a i • J z u f := by
    rw [hz, MultilinearMap.map_update_smul, Function.update_eq_self,
      LinearMap.smul_apply, LinearMap.smul_apply]
  have ht := hJ z u f hf
  rw [hu, map_smul, LinearMap.smul_apply] at ht
  simp_rw [hs] at ht
  rw [add_smul, add_smul, Finset.sum_smul, ← sub_sub, ← sub_sub]
  exact ht

/-- The sum of the inverse powers is subtracted from the weight.

Blueprint: unitary_shimura.cell_commutator
-/
theorem IsCellMap.inverse_weight (hJ : IsCellMap B C T L c H h J)
    (e : ∀ i, (R i)ˣ) (he : ∀ i, H i * (e i).val - (e i).val * H i = a i • (e i).val)
    (k : S → ℕ) (hu : h * u - u * h = (-b) • u) (f : F) (hf : f ∈ T) :
    let j := J (fun i ↦ (↑(e i)⁻¹ : R i)^(k i+1)) u
    B (j f) - j (C f) - (c - b - ∑ i, ((k i : ℂ)+1) * a i) • j f ∈ L := by
  dsimp only
  rw [sub_eq_add_neg c, sub_eq_add_neg (c + -b), ← Finset.sum_neg_distrib]
  apply hJ.weight _ hu f hf
  intro i
  rw [← Nat.cast_succ]
  exact commutator_inverse_power (e i) (he i) _

end Langlands.RealCoveringGroups.Bruhat
