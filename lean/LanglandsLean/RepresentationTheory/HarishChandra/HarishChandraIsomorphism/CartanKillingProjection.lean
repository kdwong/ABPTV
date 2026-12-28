import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# The Cartan projection and the Killing form

The triangular projection is adjoint to the Cartan inclusion for
the Killing form and its nondegenerate restriction.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] [IsKilling ℂ g]

/-- The ambient Killing form restricts nondegenerately to the Cartan.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem killingForm_restrict_cartan_nondegenerate :
    ((killingForm ℂ g).restrict h.toSubmodule).Nondegenerate := by
  exact IsKilling.traceForm_cartan_nondegenerate ℂ g h

omit [IsKilling ℂ g] in
private theorem killingForm_cartan_positiveRootSubalgebra_eq_zero
    (H : h) (Y : h) (X : positiveRootSubalgebra h H) :
    killingForm ℂ g (Y : g) (X : g) = 0 := by
  have hy : (Y : g) ∈ rootSpace h (0 : h → ℂ) := by
    rw [rootSpace_zero_eq]
    exact Y.property
  have hle : (positiveRootSubalgebra h H).toSubmodule ≤ LinearMap.ker (killingForm ℂ g (Y : g)) := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    apply iSup_le
    intro α
    apply iSup_le
    intro hα X hX
    change killingForm ℂ g (Y : g) X = 0
    apply killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ g h hy hX
    intro he
    have hz := congrFun he H
    change 0 + α H = (0 : ℂ) at hz
    rw [zero_add] at hz
    simp [hz] at hα
  exact hle X.property

omit [IsKilling ℂ g] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The projection along the positive and negative root spaces is adjoint to the Cartan inclusion.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem killingForm_cartan_projection_adjoint
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (π : g →ₗ[ℂ] h)
    (hπP : ∀ X : positiveRootSubalgebra h H, π (X : g) = 0)
    (hπH : ∀ X : h, π (X : g) = X)
    (hπN : ∀ X : positiveRootSubalgebra h (-H), π (X : g) = 0)
    (Y : h) (X : g) :
    (killingForm ℂ g).restrict h.toSubmodule Y (π X) = killingForm ℂ g (Y : g) X := by
  have hreg' (α : Module.Dual ℂ h) (hα : rootSpace h (α : h → ℂ) ≠ ⊥)
      (hαH : (α H).re = 0) : α = 0 := by
    by_contra hn
    let β : Weight ℂ h g := ⟨α, hα⟩
    have hβ : β.IsNonZero := fun hz ↦ hn (DFunLike.coe_injective hz)
    let γ : h.root := ⟨β, by simpa [LieSubalgebra.root] using hβ⟩
    exact hreg γ hαH
  have htop := negative_sup_nonnegative_rootSubalgebra_eq_top h H
  rw [nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hreg'] at htop
  have hx : X ∈ (positiveRootSubalgebra h (-H)).toSubmodule ⊔
      (h.toSubmodule ⊔ (positiveRootSubalgebra h H).toSubmodule) := htop.symm ▸ Submodule.mem_top
  obtain ⟨N, hN, W, hW, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨Z, hZ, P, hP, rfl⟩ := Submodule.mem_sup.mp hW
  have hNπ : π N = 0 := hπN ⟨N, hN⟩
  have hPπ : π P = 0 := hπP ⟨P, hP⟩
  have hZπ : π Z = ⟨Z, hZ⟩ := hπH ⟨Z, hZ⟩
  have hNY : killingForm ℂ g (Y : g) N = 0 :=
    killingForm_cartan_positiveRootSubalgebra_eq_zero h (-H) Y ⟨N, hN⟩
  have hPY : killingForm ℂ g (Y : g) P = 0 :=
    killingForm_cartan_positiveRootSubalgebra_eq_zero h H Y ⟨P, hP⟩
  simp only [map_add, hNπ, hPπ, hZπ, hNY, hPY, zero_add, add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Nondegeneracy of the restricted Killing form determines the Cartan
projection and makes it zero on the two root subalgebras.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_killingForm_cartan_projection (H : h) :
    ∃ π : g →ₗ[ℂ] h,
      (∀ Y : h, π (Y : g) = Y) ∧
      (∀ X : positiveRootSubalgebra h H, π (X : g) = 0) ∧
      (∀ X : positiveRootSubalgebra h (-H), π (X : g) = 0) ∧
      ∀ (Y : h) (X : g),
        (killingForm ℂ g).restrict h.toSubmodule Y (π X) = killingForm ℂ g (Y : g) X := by
  let C := (killingForm ℂ g).restrict h.toSubmodule
  let e := C.flip.toDual (killingForm_restrict_cartan_nondegenerate h).flip
  let Q : g →ₗ[ℂ] Module.Dual ℂ h :=
    LinearMap.mk₂ ℂ (fun X (Y : h) ↦ killingForm ℂ g (Y : g) X)
      (fun X Z Y ↦ map_add (killingForm ℂ g (Y : g)) X Z)
      (fun c X Y ↦ map_smul (killingForm ℂ g (Y : g)) c X)
      (fun X Y Z ↦ map_add ((killingForm ℂ g).flip X) (Y : g) (Z : g))
      (fun c X Y ↦ map_smul ((killingForm ℂ g).flip X) c (Y : g))
  let π := e.symm.toLinearMap.comp Q
  have hπ (Y : h) (X : g) : C Y (π X) = killingForm ℂ g (Y : g) X :=
    DFunLike.congr_fun (e.apply_symm_apply (Q X)) Y
  refine ⟨π, ?_, ?_, ?_, hπ⟩
  · intro Y
    apply e.injective
    ext Z
    exact hπ Z Y
  · intro X
    apply e.injective
    ext Y
    change C Y (π (X : g)) = C Y 0
    rw [hπ, map_zero]
    exact killingForm_cartan_positiveRootSubalgebra_eq_zero h H Y X
  · intro X
    apply e.injective
    ext Y
    change C Y (π (X : g)) = C Y 0
    rw [hπ, map_zero]
    exact killingForm_cartan_positiveRootSubalgebra_eq_zero h (-H) Y X

end Langlands.RealCoveringGroups
