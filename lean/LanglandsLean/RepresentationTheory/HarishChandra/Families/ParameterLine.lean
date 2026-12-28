import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Multiplication by the parameter and affine endomorphisms -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "PV" => PolynomialModule ℂ V

/-- Multiplication by the indeterminate on vector polynomials.

Blueprint: harish_chandra.parameter_line
-/
def parameter (V : Type*) [AddCommGroup V] [Module ℂ V] : End ℂ (PolynomialModule ℂ V) :=
  ((LinearMap.lsmul ℂ[X] (PolynomialModule ℂ V)) X).restrictScalars ℂ

/-- Linear interpolation acts on vector polynomials.

Blueprint: harish_chandra.parameter_line
-/
def affineLift (A : ℂ → End ℂ V) : End ℂ PV :=
  PolynomialModule.map ℂ (A 0) + parameter V * PolynomialModule.map ℂ (A 1 - A 0)

end Langlands.HarishChandra.Jacquet
