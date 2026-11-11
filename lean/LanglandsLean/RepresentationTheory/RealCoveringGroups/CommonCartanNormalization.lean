import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CommonBorelOriginalLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalInducingNormalization

/-!
# The same common Cartan and exact original normalization identities

The actual original differential relation identifies the literal Cartan
inverse images. The actual coordinate formulas retain the exact transition
map on the full original Cartan, and identify the original lifted
logarithms and finite sets of positive root functionals.

`Multiplicative V` denotes the original additive Cartan coordinates.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section LieAlgebra

variable {L L₁ L₂ : Type*}
  [LieRing L] [LieAlgebra ℝ L]
  [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]

set_option backward.isDefEq.respectTransparency false in
/-- The actual original differential relation identifies the literal
original inverse-image Cartan Lie subalgebras.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonCartan_inverseImages_eq
    (d₁ : L →ₗ⁅ℝ⁆ L₁) (d₂ : L →ₗ⁅ℝ⁆ L₂) (e : L₁ ≃ₗ⁅ℝ⁆ L₂)
    (hrel : ∀ X : L, e (d₁ X) = d₂ X)
    (a₁ : LieSubalgebra ℝ L₁) (a₂ : LieSubalgebra ℝ L₂)
    (hmap : a₁.map e.toLieHom = a₂) : a₁.comap d₁ = a₂.comap d₂ := by
  ext X
  change d₁ X ∈ a₁ ↔ d₂ X ∈ a₂
  rw [← hrel X, ← hmap]
  constructor
  · intro hX
    exact ⟨d₁ X, hX, rfl⟩
  · rintro ⟨Y, hY, hYX⟩
    exact e.injective hYX ▸ hY

set_option backward.isDefEq.respectTransparency false in
/-- The original common Cartan coordinates have exactly the transition
map induced by the original ambient Lie equivalence and base coordinates.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonCartan_coordinate_transition_eq
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (d₁ : L →ₗ⁅ℝ⁆ L₁) (d₂ : L →ₗ⁅ℝ⁆ L₂) (e : L₁ ≃ₗ⁅ℝ⁆ L₂)
    (hrel : ∀ X : L, e (d₁ X) = d₂ X)
    (a : LieSubalgebra ℝ L) (a₁ : LieSubalgebra ℝ L₁) (a₂ : LieSubalgebra ℝ L₂)
    (hmap : a₁.map e.toLieHom = a₂)
    (c₁ : a₁ ≃ₗ[ℝ] V₁) (c₂ : a₂ ≃ₗ[ℝ] V₂)
    (A₁ : a ≃ₗ[ℝ] V₁) (A₂ : a ≃ₗ[ℝ] V₂)
    (hA₁ : ∀ X : a, d₁ (X : L) = (c₁.symm (A₁ X) : L₁))
    (hA₂ : ∀ X : a, d₂ (X : L) = (c₂.symm (A₂ X) : L₂)) :
    A₂.symm.trans A₁ = c₂.symm.trans
      ((e.ofSubalgebras a₁ a₂ hmap).symm.toLinearEquiv.trans c₁) := by
  let f := e.ofSubalgebras a₁ a₂ hmap
  ext v
  let X := A₂.symm v
  have hv : f (c₁.symm (A₁ X)) = c₂.symm v := by
    apply Subtype.ext
    change e (c₁.symm (A₁ X) : L₁) = (c₂.symm v : L₂)
    rw [← hA₁, hrel, hA₂, A₂.apply_symm_apply]
  have hpre : c₁.symm (A₁ X) = f.symm (c₂.symm v) := by
    exact (f.symm_apply_apply _).symm.trans (congrArg f.symm hv)
  have h := congrArg c₁ hpre
  change A₁ X = c₁ (f.symm (c₂.symm v))
  simpa only [c₁.apply_symm_apply] using h

end LieAlgebra

section Coordinates

variable {B B₁ B₂ A V₁ V₂ : Type*} [Group B] [Group B₁] [Group B₂]
  [AddCommGroup A] [Module ℝ A]
  [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

/-- The original global coordinate identity gives equality of the two
literal original lifted logarithms on the same common Cartan.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonCartan_lifted_logarithms_eq
    (q₁ : B →* B₁) (q₂ : B →* B₂)
    (log₁ : B₁ →* Multiplicative V₁) (log₂ : B₂ →* Multiplicative V₂)
    (A₁ : A ≃ₗ[ℝ] V₁) (A₂ : A ≃ₗ[ℝ] V₂)
    (loghat₁ loghat₂ : B →* Multiplicative A)
    (hhat₁ : ∀ b, A₁ (loghat₁ b).toAdd = (log₁ (q₁ b)).toAdd)
    (hhat₂ : ∀ b, A₂ (loghat₂ b).toAdd = (log₂ (q₂ b)).toAdd)
    (hlog : ∀ b, (log₁ (q₁ b)).toAdd = (A₂.symm.trans A₁) (log₂ (q₂ b)).toAdd) :
    loghat₁ = loghat₂ := by
  apply MonoidHom.ext
  intro b
  apply Multiplicative.toAdd.injective
  apply A₁.injective
  rw [hhat₁, hlog, ← hhat₂]
  change A₁ (A₂.symm (A₂ (loghat₂ b).toAdd)) = A₁ (loghat₂ b).toAdd
  rw [A₂.symm_apply_apply]

open scoped Classical in
/-- The two literal original positive-root images on the common
Cartan are equal under the exact original coordinate transition.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem commonCartan_positiveRoot_images_eq
    (A₁ : A ≃ₗ[ℝ] V₁) (A₂ : A ≃ₗ[ℝ] V₂)
    (roots₁ : Finset (V₁ →ₗ[ℝ] ℝ)) (roots₂ : Finset (V₂ →ₗ[ℝ] ℝ))
    (hroots : roots₂ = roots₁.image
      (fun α ↦ α.comp (A₂.symm.trans A₁).toLinearMap)) :
    roots₂.image (fun β ↦ β.comp A₂.toLinearMap) =
      roots₁.image (fun α ↦ α.comp A₁.toLinearMap) := by
  classical
  calc
    roots₂.image (fun β ↦ β.comp A₂.toLinearMap) =
        (roots₁.image (fun α ↦ α.comp (A₂.symm.trans A₁).toLinearMap)).image
          (fun β ↦ β.comp A₂.toLinearMap) := congrArg _ hroots
    _ = _ := by
      rw [Finset.image_image]
      congr 1
      funext α
      ext X
      change α (A₁ (A₂.symm (A₂ X))) = α (A₁ X)
      rw [A₂.symm_apply_apply]

end Coordinates

end Langlands.RealCoveringGroups
