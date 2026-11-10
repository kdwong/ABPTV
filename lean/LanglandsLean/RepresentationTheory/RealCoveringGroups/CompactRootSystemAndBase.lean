import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedReductiveLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCartanRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFixedCartan
import LanglandsLean.AlgebraicGroups.RootData.EmbeddedBaseCartanElement

/-!
# The original compact root system and its prescribed base

Home node: unitary_shimura.compact_root_system_and_base.
The root span is literally the span of the original Cartan root functionals.
The coweight space is the actual derived Cartan, and the regular element
is constructed from an arbitrary prescribed usual base. Draft: unverified.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- The actual inverse-image compact Cartan has its original reduced
crystallographic root system and a compatible element for every usual base.

Blueprint: unitary_shimura.compact_root_system_and_base
-/
theorem exists_compact_rootSystem_with_base_element
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : A.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    let D := derivedSeries ℂ (ℂ ⊗[ℝ] U) 1
    let A' := A.comap D.incl
    let S := Set.range fun i : A.root ↦ (i.1 : A →ₗ[ℂ] ℂ)
    ∃ P : RootPairing A.root ℂ (Submodule.span ℂ S) A',
      P.IsRootSystem ∧ P.IsCrystallographic ∧ P.IsReduced ∧
      (∀ i : A.root, (P.root i : Dual ℂ A) = (i.1 : A →ₗ[ℂ] ℂ)) ∧
      ∀ Δ : P.Base, ∃ H₀ : A,
        (∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) ∧
        (∀ i : A.root, (i.1 H₀).im = 0 ∧ i.1 H₀ ≠ 0) ∧
        ∀ i : A.root, Δ.IsPos i ↔ 0 < (i.1 H₀).re := by
  classical
  dsimp only
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let A := complexifiedLieSubalgebra (b.comap d)
  let : A.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  have hfix (X : U) : θ (d X) = d X := by
    apply (mem_fixedLieSubalgebra θ (d X)).mp
    change d X ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨X, rfl⟩
  let : HasCentralRadical ℂ (ℂ ⊗[ℝ] U) :=
    hasCentralRadical_complexification_of_fixed_image θ hθ d hd hfix
  let D := derivedSeries ℂ (ℂ ⊗[ℝ] U) 1
  let A' := A.comap D.incl
  let : A'.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries A
  let : IsTriangularizable ℂ A (ℂ ⊗[ℝ] U) := inferInstance
  let S := Set.range fun i : A.root ↦ (i.1 : A →ₗ[ℂ] ℂ)
  obtain ⟨_, _, P, hP, hPZ, hPred, hroot, _⟩ :=
    exists_rootSystem_on_ambientRootSpan_of_hasCentralRadical A
      (LinearEquiv.refl ℂ A) S rfl
  have hroot_eval (i : A.root) (H : A) :
      ((Submodule.span ℂ S).subtype (P.root i)) H = i.1 H := by
    change (P.root i : Dual ℂ A) H = _
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, Weight.toLinear_apply] using
      congrArg (fun f : Dual ℂ A ↦ f H) (hroot i)
  refine ⟨P, hP, hPZ, hPred, ?_, ?_⟩
  · intro i
    simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id] using hroot i
  · intro Δ
    obtain ⟨H₀, _, hheight, hreal, hpositive⟩ :=
      Langlands.RootData.exists_cartan_element_embedded_root_eq_height P Δ
        (Submodule.span ℂ S).subtype Subtype.coe_injective
    refine ⟨H₀, ?_, ?_, ?_⟩
    · intro i
      simpa only [hroot_eval] using hheight i
    · intro i
      simpa only [hroot_eval] using hreal i
    · intro i
      simpa only [hroot_eval] using hpositive i

end Langlands.RealCoveringGroups
