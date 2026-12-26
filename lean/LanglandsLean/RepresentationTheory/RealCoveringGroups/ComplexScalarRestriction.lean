import Mathlib.Analysis.Complex.Basic

/-! # Restriction of scalars from the complex numbers to the real numbers -/

noncomputable section

namespace Langlands.RealCoveringGroups

local instance complexEndRealAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Algebra ℝ (Module.End ℂ V) := Algebra.compHom _ Complex.ofRealHom

local instance complexModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance complexModuleScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

end Langlands.RealCoveringGroups
