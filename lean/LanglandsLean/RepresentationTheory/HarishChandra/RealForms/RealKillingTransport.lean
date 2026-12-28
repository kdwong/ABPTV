import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealTraceComplex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Lie.Killing

/-! # Transport of the Killing form under a conjugation -/

noncomputable section

open Module LieAlgebra
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Module.Finite ℂ g] (τ : g →ₗ⋆[ℂ] g) (ht : Function.Involutive τ)
  (hb : ∀ X Y, τ ⁅X,Y⁆ = ⁅τ X,τ Y⁆)

include ht hb

/-- The real part of the complex Killing form is invariant under conjugation.

Blueprint: harish_chandra.real_killing_transport
-/
theorem real_killing_transport (X Y : g) :
    (killingForm ℂ g (τ X) (τ Y)).re = (killingForm ℂ g X Y).re := by
  have : Module.Finite ℝ g := Module.Finite.trans ℂ g
  let S : End ℝ g :=
    { toFun := τ
      map_add' := map_add τ
      map_smul' := fun r x ↦ by
        change τ (r • x) = r • τ x
        rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul] }
  have hS : S * S = 1 := LinearMap.ext ht
  let T := (ad ℂ g X).comp (ad ℂ g Y)
  let T' := (ad ℂ g (τ X)).comp (ad ℂ g (τ Y))
  have he : T'.restrictScalars ℝ = S * (T.restrictScalars ℝ * S) := by
    refine LinearMap.ext fun v ↦ ?_
    change ⁅τ X,⁅τ Y,v⁆⁆ = τ ⁅X,⁅Y,τ v⁆⁆
    rw [hb,hb,ht]
  change (LinearMap.trace ℂ g T').re = (LinearMap.trace ℂ g T).re
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [← Casimir.real_trace_complex,← Casimir.real_trace_complex,he,
    LinearMap.trace_mul_comm ℝ S,mul_assoc,hS,mul_one]

/-- Symmetry of the real bilinear form obtained by twisting the second argument.

Blueprint: harish_chandra.real_killing_transport
-/
theorem twisted_killing_symmetric (X Y : g) :
    (killingForm ℂ g X (τ Y)).re = (killingForm ℂ g Y (τ X)).re := by
  rw [← real_killing_transport τ ht hb X (τ Y),ht,killingForm,LieModule.traceForm_comm]

end Langlands.HarishChandra.Jacquet
