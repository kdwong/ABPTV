import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeWalls
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Complexification of the distinct relative wall forms -/

noncomputable section

open Module TensorProduct

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- A real linear form extended to a complexified parameter space.

Blueprint: unitary_shimura.complex_walls
-/
def complexWall (f : Dual ℝ L) : Dual ℂ (ℂ ⊗[ℝ] L) :=
  (AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap.comp (f.baseChange ℂ)

/-- Formula on pure tensors.

Blueprint: unitary_shimura.complex_walls
-/
theorem complexWall_tmul (f : Dual ℝ L) (z : ℂ) (y : L) :
    complexWall f (z ⊗ₜ[ℝ] y) = z * (f y : ℂ) := by
  rw [complexWall,LinearMap.comp_apply,LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe,AlgebraTensorModule.rid_tmul,Complex.real_smul,mul_comm]

/-- Complexification separates distinct forms.

Blueprint: unitary_shimura.complex_walls
-/
theorem complexWall_injective : Function.Injective (complexWall (L := L)) := by
  intro f g h
  ext y
  have he := LinearMap.congr_fun h (1 ⊗ₜ[ℝ] y)
  simpa only [complexWall_tmul,one_mul,Complex.ofReal_inj] using he

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P : RootPairing ι ℝ X Y} {J : Set ι} {ξ : X}

/-- Common normalization in the complexified Levi space.

Blueprint: unitary_shimura.complex_walls
-/
theorem complexWall_one (hξ : ξ ∈ leviSpace P J) (t : ↥(relativeWalls P J ξ)) :
    complexWall t.val (1 ⊗ₜ[ℝ] (⟨ξ,hξ⟩ : leviSpace P J)) = 1 := by
  rw [complexWall_tmul,relative_wall_one P J ξ hξ t,Complex.ofReal_one,one_mul]

/-- When extra character directions are allowed, restriction to
the real parameter space suffices.

Blueprint: unitary_shimura.complex_walls
-/
theorem wall_extension {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
    (hξ : ξ ∈ leviSpace P J) (j : leviSpace P J → Ω)
    (α : ↥(relativeWalls P J ξ) → Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ)) :
    Function.Injective α ∧ ∀ t, α t (j ⟨ξ,hξ⟩) = 1 := by
  refine ⟨fun s t h ↦ Subtype.ext (LinearMap.ext fun y ↦ Complex.ofReal_injective ?_),?_⟩
  · rw [← he,← he,h]
  · intro t
    rw [he,relative_wall_one P J ξ hξ t,Complex.ofReal_one]

end Langlands.RealCoveringGroups.StandardIntegral
