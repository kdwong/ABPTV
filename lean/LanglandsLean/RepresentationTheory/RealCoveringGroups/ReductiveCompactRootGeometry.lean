import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactDifferentialDerivedIdeal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSystemAndBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootReflection

/-!
# Compact Cartan geometry for the original reductive ambient algebra

Home node: unitary_shimura.reductive_compact_root_geometry.
Only the codomain of the actual differential is restricted to the derived
ideal. The compact Lie algebra, Cartan inverse image, and group stay fixed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module Langlands.RootData
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

variable {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [HasCentralRadical ℝ L]
  (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
  (hθ : IsCartanInvolution (derivedLieEquiv θ))
  (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
  (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
  (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
  (hcent : ∀ x : fixedLieSubalgebra θ,
    (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b)

include θ hZ hθ hd hr hcent in
/-- The compact Cartan is the original inverse image even when the
ambient algebra has a split center.

Blueprint: unitary_shimura.reductive_compact_root_geometry
-/
theorem isCartanSubalgebra_comap_of_reductive_fixed_range :
    (b.comap d).IsCartanSubalgebra := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let b' := b.comap D.incl
  let : b'.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  obtain ⟨d', _, hd', hr', hpre, _, _⟩ :=
    exists_compact_differential_derived θ hZ d hd hr
  have hc := fixedPart_centralizes_iff_mem_derivedCartan θ hZ b hcent
  rw [hpre b]
  exact isCartanSubalgebra_comap_of_fixed_range
    (derivedLieEquiv θ) hθ d' hd' hr' b' hc

/-- The root system on the original compact root span, with a compatible
element for every prescribed base, does not require ambient semisimplicity.

Blueprint: unitary_shimura.reductive_compact_root_geometry
-/
theorem exists_reductive_compact_rootSystem_with_base_element :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : A.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_reductive_fixed_range θ hZ hθ d hd hr b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    let D := derivedSeries ℂ (ℂ ⊗[ℝ] U) 1
    let A' := A.comap D.incl
    let S := Set.range fun i : A.root ↦ (i.1 : Dual ℂ A)
    ∃ P : RootPairing A.root ℂ (Submodule.span ℂ S) A',
      P.IsRootSystem ∧ P.IsCrystallographic ∧ P.IsReduced ∧
      (∀ i : A.root, (P.root i : Dual ℂ A) = (i.1 : Dual ℂ A)) ∧
      ∀ Δ : P.Base, ∃ H₀ : A,
        (∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) ∧
        (∀ i : A.root, (i.1 H₀).im = 0 ∧ i.1 H₀ ≠ 0) ∧
        ∀ i : A.root, Δ.IsPos i ↔ 0 < (i.1 H₀).re := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let b' := b.comap D.incl
  let : b'.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  have hderived (X : U) : d X ∈ D :=
    fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ (by
      change d X ∈ (fixedLieSubalgebra θ).toSubmodule
      rw [← hr]
      exact ⟨X, rfl⟩)
  let d₀ : U →ₗ⁅ℝ⁆ D :=
    { toFun := fun X ↦ ⟨d X, hderived X⟩
      map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
      map_smul' := fun c X ↦ Subtype.ext (d.map_smul c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }
  obtain ⟨d', _, hd', hr', _, huniq, _⟩ :=
    exists_compact_differential_derived θ hZ d hd hr
  have heq : d₀ = d' := huniq d₀ (fun _ ↦ rfl)
  subst d'
  have hc := fixedPart_centralizes_iff_mem_derivedCartan θ hZ b hcent
  exact exists_compact_rootSystem_with_base_element
    (derivedLieEquiv θ) hθ d₀ hd' hr' b' hc

end Langlands.RealCoveringGroups
