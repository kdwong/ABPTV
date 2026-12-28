import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter

/-! # Weyl transport on the complexified split summand -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y)

local notation "D" => (Dual ℝ X × Dual ℝ X)

/-- Evaluation of a complexified split direction on a real weight.

Blueprint: unitary_shimura.split_variables
-/
def splitValue (y : D) (η : X) : ℂ := y.1 η + Complex.I * (y.2 η : ℂ)

/-- Precomposition on both parts of a split direction.

Blueprint: unitary_shimura.split_variables
-/
def splitPull (w : P.weylGroup) (y : D) : D :=
  (y.1.comp (P.weylGroupRootRep w),y.2.comp (P.weylGroupRootRep w))

/-- The identity fixes each direction.

Blueprint: unitary_shimura.split_transport
-/
theorem splitPull_one (y : D) : splitPull P 1 y = y := by
  simp only [splitPull,map_one,Module.End.one_eq_id,LinearMap.comp_id]

/-- Transport is a right action.

Blueprint: unitary_shimura.split_transport
-/
theorem splitPull_mul (w v : P.weylGroup) (y : D) :
    splitPull P (w * v) y = splitPull P v (splitPull P w y) := by
  unfold splitPull
  rw [map_mul]
  rfl

/-- The Weyl action on weights is adjoint to transport.

Blueprint: unitary_shimura.split_transport
-/
theorem splitValue_pull (w : P.weylGroup) (y : D) (η : X) :
    splitValue (splitPull P w y) η = splitValue y (w • η) := rfl

/-- The real form recovers ordinary evaluation.

Blueprint: unitary_shimura.split_transport
-/
theorem splitValue_real (y : Dual ℝ X) (η : X) :
    splitValue (y,0) η = (y η : ℂ) := by
  simp [splitValue]

/-- Real directions alone separate weights.

Blueprint: unitary_shimura.split_transport
-/
theorem splitValue_separates {a b : X} (h : a ≠ b) :
    ∃ y : D, splitValue y a ≠ splitValue y b := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℝ (sub_ne_zero.mpr h)
  rw [map_sub,sub_ne_zero] at hl
  exact ⟨(l,0),by rw [splitValue_real,splitValue_real]; exact fun he ↦ hl (Complex.ofReal_injective he)⟩

end Langlands.RealCoveringGroups.StandardIntegral
