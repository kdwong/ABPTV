import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellAction

/-! # Bruhat filtration by images of localized tensors -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.Bruhat

open HarishChandra.Jacquet

universe u

variable {ι X Y E D : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
  (P : RootPairing ι ℝ X Y) (b : P.Base) (J : Set ι)
  (m : ι → ℝ) (ξ ρM : X) (x : Dual ℝ X)
  (H : Dual ℝ X → End ℂ E) (N : Set (End ℂ E)) (A : End ℂ D)

/-- An image of a localized monomial and a transverse word, taken
modulo the preceding filtration space. The last condition refers only
to order zero on the identity cell.

Blueprint: unitary_shimura.cell_filtration
-/
inductive IsCellTerm (L : Submodule ℂ (Dual ℂ D)) (U₀ : Submodule ℂ D) :
    (Dual ℂ E →ₗ[ℂ] Dual ℂ D) → Prop where
  | of_word (w : P.weylGroup)
      (hw : ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))
      {S : Type u} [Fintype S] {R : S → Type u} [∀ i, Ring (R i)] [∀ i, Algebra ℂ (R i)]
      (α : S → ι) (r k : S → ℕ)
      (hα : ∀ j, α j ∈ inversions P b w⁻¹) (hr : ∀ j, 0 < r j)
      (hm : ∀ i, (∑ j with α j = i, (r j : ℝ)) =
        if i ∈ inversions P b w⁻¹ then m i else 0)
      (a : ∀ i, R i) (e : ∀ i, (R i)ˣ)
      (he : ∀ j, a j * (e j).val - (e j).val * a j =
        (((r j : ℝ) * x (P.root (α j)) : ℝ) : ℂ) • (e j).val)
      {U : Type u} [Ring U] [Algebra ℂ U] (h : U) (l : List U)
      (hl : ∀ Z ∈ l, ∃ (i : ι) (d : ℕ), 0 < d ∧ b.IsPos i ∧
        b.IsPos (P.weylGroupToPerm w⁻¹ i) ∧
        P.root (P.weylGroupToPerm w⁻¹ i) ∉ Submodule.span ℝ (P.root '' J) ∧
        h * Z - Z * h = (-(((d : ℝ) * x (P.root i) : ℝ) : ℂ)) • Z)
      (c : ℂ) (hc : c.re = x (w • (ξ - (restrictedHalfSum P b m - ρM))))
      (T : MultilinearMap ℂ R (U →ₗ[ℂ] Dual ℂ E →ₗ[ℂ] Dual ℂ D))
      (hT : IsCellMap (-A.dualMap) (-(H (x.comp (P.weylGroupRootRep w))).dualMap)
        (torsion N) L c a h T)
      (h₀ : w = 1 → ∀ f ∈ torsion N, T (fun i ↦ (↑(e i)⁻¹ : R i)^(k i+1)) 1 f ∈
        L ⊔ U₀.dualAnnihilator) :
      IsCellTerm L U₀ (T (fun i ↦ (↑(e i)⁻¹ : R i)^(k i+1)) l.prod)

/-- The spanning assertion on the localized tensors, before computing
their adjoint weights.

Blueprint: unitary_shimura.cell_filtration
-/
def HasCellFiltration (N₀ : Set (End ℂ D)) (U₀ : Submodule ℂ D) : Prop :=
  ∃ (F : ℕ → Submodule ℂ (Dual ℂ D)) (s : ℕ),
    torsion N₀ ≤ F s ∧ F 0 = ⊥ ∧
    (∀ i ≤ s, ∀ f ∈ F i, (-A.dualMap) f ∈ F i) ∧
    ∀ i < s, F i ≤ F (i+1) ∧ F (i+1) ≤ F i ⊔
      ⨆ j : {j // IsCellTerm.{u} P b J m ξ ρM x H N A (F i) U₀ j}, (torsion N).map j.val

end Langlands.RealCoveringGroups.Bruhat
