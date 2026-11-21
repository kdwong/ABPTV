import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseChange
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # Rational restriction of a real root system

Rational root data are obtained by the standard restriction-of-scalars construction,
not supplied as an unrelated root system. Integer Cartan pairings and the structural
properties needed in the associated construction are preserved.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open Set Submodule LinearMap

variable {I X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (Q : RootPairing I ℝ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]

local instance rationalRestrictionModuleX : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
local instance rationalRestrictionModuleY : Module ℚ Y := Module.compHom Y (algebraMap ℚ ℝ)

local instance rationalTowerX : IsScalarTower ℚ ℝ X :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
local instance rationalTowerY : IsScalarTower ℚ ℝ Y :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

instance rationalRootPairing_crystallographic : Q.restrictScalarsRat.IsCrystallographic where
  exists_value i j := by
    obtain ⟨n, hn⟩ := RootPairing.IsValuedIn.exists_value (P := Q) (S := ℤ) i j
    refine ⟨n, ?_⟩
    apply FaithfulSMul.algebraMap_injective ℚ ℝ
    simpa using hn.trans (Q.restrictScalars_pairing ℚ i j).symm

/-- Integer Cartan pairings are unchanged by rational restriction. -/
theorem rationalRootPairing_pairingIn (i j : I) :
    Q.restrictScalarsRat.pairingIn ℤ i j = Q.pairingIn ℤ i j := by
  apply Int.cast_injective (α := ℝ)
  calc
    (Q.restrictScalarsRat.pairingIn ℤ i j : ℝ) =
        ((Q.restrictScalarsRat.pairingIn ℤ i j : ℚ) : ℝ) := by norm_cast
    _ = (Q.restrictScalarsRat.pairing i j : ℝ) :=
      congrArg (algebraMap ℚ ℝ) (Q.restrictScalarsRat.algebraMap_pairingIn ℤ i j)
    _ = Q.pairing i j := Q.restrictScalars_pairing ℚ i j
    _ = (Q.pairingIn ℤ i j : ℝ) := (Q.algebraMap_pairingIn ℤ i j).symm

instance rationalRootPairing_reduced [Q.IsReduced] : Q.restrictScalarsRat.IsReduced where
  eq_or_eq_neg i j h := by
    have hreal : ¬ LinearIndependent ℝ ![Q.root i, Q.root j] := by
      intro hl
      apply h
      have hh : LinearIndependent ℚ
          ((Submodule.subtype (Submodule.span ℚ (Set.range Q.root))) ∘
            ![Q.restrictScalarsRat.root i, Q.restrictScalarsRat.root j]) := by
        have he : (Submodule.subtype (Submodule.span ℚ (Set.range Q.root))) ∘
            ![Q.restrictScalarsRat.root i, Q.restrictScalarsRat.root j] =
            ![Q.root i, Q.root j] := by
          funext k
          fin_cases k <;> rfl
        rw [he]
        exact hl.restrict_scalars' ℚ
      exact LinearIndependent.of_comp _ hh
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := Q) i j hreal with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

end Langlands.RealCoveringGroups




