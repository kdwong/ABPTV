import LanglandsLean.AlgebraicGroups.RootData.CoordinateRootDatumBaseChange
import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Classical coordinates of the actual integral F4 root datum

Home node: root_data.f4_root_datum_coordinates.
The existing fundamental-weight root table is retained. All comparisons
use exact rational coordinate equalities. Draft: verification is deferred.
-/

noncomputable section

open Module Set Matrix
open scoped BigOperators Classical

namespace Langlands.RootData

private def f4CoordinateEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 1 - v 2, v 2 - v 3, 2 * v 3, v 0 - v 1 - v 2 - v 3]
  invFun w := ![w 0 + 2 * w 1 + (3 / 2 : ℝ) * w 2 + w 3,
    w 0 + w 1 + w 2 / 2, w 1 + w 2 / 2, w 2 / 2]
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp <;> ring

private def f4CoordinateBasis : Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  (Pi.basisFun ℝ (Fin 4)).map f4CoordinateEquiv

private theorem mem_rootSetF4_iff_four_signs {V : Type*}
    [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 4) ℝ V) (x : V) :
    x ∈ rootSetF4 e ↔ x ∈ rootSetB e ∨
      ∃ a b c d : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
        (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
        x = (1 / 2 : ℝ) • (a • e 0 + b • e 1 + c • e 2 + d • e 3) := by
  constructor
  · rintro (hx | ⟨ε, hε, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨ε 0, ε 1, ε 2, ε 3, hε 0, hε 1, hε 2, hε 3,
        by simpa only [Fin.sum_univ_four] using hx⟩
  · rintro (hx | ⟨a, b, c, d, ha, hb, hc, hd, hx⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨![a, b, c, d], ?_, ?_⟩
      · intro i
        fin_cases i <;> assumption
      · simpa [Fin.sum_univ_four] using hx

attribute [local simp] f4CoordinateBasis f4CoordinateEquiv
  TauCeti.DynkinType.f4Root Pi.single_apply Fin.ext_iff TauCeti.piAlgebraMap_apply

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The actual real extension of the original F4 datum has the usual
coordinate root set, in an explicitly constructed basis.

Blueprint: root_data.f4_root_datum_coordinates
-/
theorem exists_rootSetF4_f4_coordinateBaseChange :
    ∃ e : Basis (Fin 4) ℝ (Fin 4 → ℝ),
      range (TauCeti.rootPairingBaseChange ℝ
        TauCeti.DynkinType.f4SimplyConnectedRootDatum
        TauCeti.DynkinType.f4SimplyConnectedRootDatum_toLinearMap_apply_apply).root =
          rootSetF4 e := by
  classical
  let Q := TauCeti.DynkinType.f4SimplyConnectedRootDatum
  let P := TauCeti.rootPairingBaseChange ℝ Q
    TauCeti.DynkinType.f4SimplyConnectedRootDatum_toLinearMap_apply_apply
  refine ⟨f4CoordinateBasis, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rw [mem_rootSetF4_iff_four_signs]
    fin_cases i
    · refine Or.inl (Or.inr ⟨1, 2, by decide, 1, -1,
        Or.inl rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨2, 3, by decide, 1, -1,
        Or.inl rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨3, 1, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, -1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, -1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨2, 1, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, -1, 1, -1, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨2, 3, by decide, 1, 1,
        Or.inl rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, -1, 1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 1, by decide, 1, -1,
        Or.inl rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 3, by decide, 1, -1,
        Or.inl rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨1, 1, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, 1, -1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 3, by decide, 1, 1,
        Or.inl rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, 1, -1, 1, Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 2, by decide, 1, -1,
        Or.inl rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 2, by decide, 1, 1,
        Or.inl rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, 1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 3, by decide, 1, -1,
        Or.inl rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨0, 1, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 3, by decide, 1, 1,
        Or.inl rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 2, by decide, 1, 1,
        Or.inl rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 1, by decide, 1, 1,
        Or.inl rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 2, by decide, -1, 1,
        Or.inr rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨2, 3, by decide, -1, 1,
        Or.inr rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨3, -1, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, 1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, 1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨2, -1, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, 1, -1, 1, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨2, 3, by decide, -1, -1,
        Or.inr rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, 1, -1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 1, by decide, -1, 1,
        Or.inr rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 3, by decide, -1, 1,
        Or.inr rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨1, -1, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, -1, 1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 3, by decide, -1, -1,
        Or.inr rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, -1, 1, -1, Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 2, by decide, -1, 1,
        Or.inr rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨1, 2, by decide, -1, -1,
        Or.inr rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, -1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 3, by decide, -1, 1,
        Or.inr rfl, Or.inl rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inr ⟨-1, -1, -1, -1, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, ?_⟩
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inl ⟨0, -1, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 3, by decide, -1, -1,
        Or.inr rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 2, by decide, -1, -1,
        Or.inr rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
    · refine Or.inl (Or.inr ⟨0, 1, by decide, -1, -1,
        Or.inr rfl, Or.inr rfl, ?_⟩)
      ext j
      fin_cases j <;> norm_num [P, Q]
  · intro hx
    rw [mem_rootSetF4_iff_four_signs] at hx
    rcases hx with hx | ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    · rcases hx with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
      · fin_cases i <;> rcases hε with rfl | rfl
        · refine ⟨⟨20, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨44, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨11, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨35, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨5, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨29, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨2, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨26, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
      · fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
        all_goals rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
        · refine ⟨⟨23, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨9, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨33, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨47, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨22, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨15, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨39, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨46, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨21, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨18, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨42, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨45, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨23, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨33, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨9, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨47, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨16, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨24, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨40, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨13, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨10, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨34, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨37, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨22, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨39, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨15, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨46, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨16, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨24, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨40, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨7, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨1, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨25, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨31, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨21, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨42, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨18, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨45, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨13, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨34, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨10, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨37, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨7, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨25, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨1, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
        · refine ⟨⟨31, by decide⟩, ?_⟩
          ext j
          fin_cases j <;> norm_num [P, Q]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · refine ⟨⟨19, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨17, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨14, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨12, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨8, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨6, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨4, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨3, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨27, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨28, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨30, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨32, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨36, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨38, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨41, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]
      · refine ⟨⟨43, by decide⟩, ?_⟩
        ext j
        fin_cases j <;> norm_num [P, Q]

end Langlands.RootData
