import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ScalarConvergence

/-! # Convergence in the positive chamber -/

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace Langlands.RealCoveringGroups.Iwasawa

variable {G N : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableSingletonClass G] [MeasurableSpace N] {μ : Measure N}

variable {I X Y : Type*} [Fintype I] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] {P : RootPairing I ℝ X Y} [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] {b : P.Base} {J : Set I} {ν : Y →ₗ[ℝ] ℝ}

set_option maxHeartbeats 700000 in
/-- The scalar absolute convergence needed for the tempered estimate,
for every strictly positive multiple of the real inducing parameter.

Blueprint: unitary_shimura.positive_convergence
-/
theorem positive_convergence (hν : IsParabolicallyPositive P b J ν)
    (ι : N → G) (hi : AEMeasurable ι μ)
    (D L : ℕ → G → ℝ) (α β : ℕ → Measure G) [∀ i, SFinite (α i)] [∀ i, SFinite (β i)]
    (n : ℕ) (h₀ : α 0 = Measure.dirac 1) (hn : α n = μ.map ι)
    (hD : ∀ i, Measurable (D i)) (hL : ∀ i, Measurable (L i))
    (hm : ∀ i < n, ((β i).prod (α i)).map (fun p : G × G ↦ p.2 * p.1) = α (i+1))
    (E F : ℕ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (dx : ∀ i, Measure (E i)) (dy : ∀ i, Measure (F i))
    [∀ i, (dx i).IsAddHaarMeasure] [∀ i, (dy i).IsAddHaarMeasure]
    (u : ∀ i, E i × F i → G) (hu : ∀ i < n, Measurable (u i))
    (hβ : ∀ i < n, β i = ((dx i).prod (dy i)).map (u i))
    (γ : ℕ → I) (hγ : ∀ i < n, b.IsPos (γ i) ∧
      P.coroot (γ i) ∉ Submodule.span ℝ (P.coroot '' J))
    (he : ∀ i < n, ∀ p : E i × F i,
      let d := Real.log ((1 + ‖p.1‖ ^ 2) ^ 2 + ‖p.2‖ ^ 2)
      D i (u i p) = -(((finrank ℝ (E i) : ℝ) + 2 * finrank ℝ (F i)) / 4) * d ∧
        L i (u i p) = -(ν (P.coroot (γ i)) / 4) * d)
    (hs : ∀ i < n, ∀ x, ∃ (T : G → G) (s : ℝ), AEMeasurable T (β i) ∧
      (β i).map T = ENNReal.ofReal (Real.exp s) • β i ∧ ∀ᵐ y ∂β i,
        D i (y*x) = D i (T y) + D (i+1) x - s ∧ L i (y*x) = L i (T y) + L (i+1) x)
    (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun y ↦ Real.exp (D 0 (ι y) + δ * L 0 (ι y))) μ := by
  let f := fun i x ↦ Real.exp (D i x + δ * L i x)
  let t := fun i ↦ δ * ν (P.coroot (γ i)) / 2
  refine rank_one_string ι hi f α β n h₀ hn
    (fun i ↦ ((hD i).add ((hL i).const_mul δ)).exp)
    (fun x ↦ (Real.exp_pos _).le) hm E F dx dy u hu hβ t ?_ ?_ ?_
  · intro i hi
    exact div_pos (mul_pos hδ (hν.outside (hγ i hi).1 (hγ i hi).2)) (by norm_num)
  · intro i hi p
    obtain ⟨hd, hl⟩ := he i hi p
    unfold f t
    rw [hd, hl, Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  · intro i hi x
    obtain ⟨T, s, ht, hT, hy⟩ := hs i hi x
    refine ⟨T, Real.exp (D (i+1) x - s + δ * L (i+1) x), ENNReal.ofReal (Real.exp s), ht,
      ENNReal.ofReal_ne_top, hT, ?_, ?_⟩
    · filter_upwards [hy] with y hy
      unfold f
      rw [hy.1, hy.2, ← Real.exp_add]
      congr 1
      ring
    · unfold f
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
      congr 1
      ring

end Langlands.RealCoveringGroups.Iwasawa
