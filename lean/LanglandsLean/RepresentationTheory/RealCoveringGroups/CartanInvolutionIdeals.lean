import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# The original Cartan involution on each simple ideal

Home node: unitary_shimura.cartan_involution_ideals.
The ideals are the actual ideals of the original Lie algebra. Positivity
rules out permutation of distinct simple ideals. Draft: unverified.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private def idealOrderIso (e : L ≃ₗ⁅ℝ⁆ L) : LieIdeal ℝ L ≃o LieIdeal ℝ L where
  toFun I := I.comap e.symm.toLieHom
  invFun I := I.comap e.toLieHom
  left_inv I := by
    ext x
    change e.symm (e x) ∈ I ↔ x ∈ I
    rw [e.symm_apply_apply]
  right_inv I := by
    ext x
    change e (e.symm x) ∈ I ↔ x ∈ I
    rw [e.apply_symm_apply]
  map_rel_iff' := by
    intro I J
    constructor
    · intro h x hx
      have hh := h (show e x ∈ I.comap e.symm.toLieHom from
        by simpa only [LieIdeal.mem_comap, LieEquiv.coe_toLieHom,
          e.symm_apply_apply] using hx)
      change e.symm (e x) ∈ J at hh
      simpa only [e.symm_apply_apply] using hh
    · intro h x hx
      exact h hx

/-- Disjoint original ideals are Killing-orthogonal: their two adjoint
endomorphisms have zero composite.

Blueprint: unitary_shimura.cartan_involution_ideals
-/
theorem killingForm_eq_zero_of_disjoint_ideals
    (I J : LieIdeal ℝ L) (hIJ : Disjoint I J)
    (X Y : L) (hX : X ∈ I) (hY : Y ∈ J) : killingForm ℝ L X Y = 0 := by
  have hcomp : (ad ℝ L X).comp (ad ℝ L Y) = 0 := by
    ext Z
    change ⁅X, ⁅Y, Z⁆⁆ = 0
    apply hIJ.le_bot
    exact ⟨lie_mem_left ℝ L I X ⁅Y, Z⁆ hX,
      lie_mem_right ℝ L J X ⁅Y, Z⁆ (lie_mem_left ℝ L J Y Z hY)⟩
  change LinearMap.trace ℝ L ((ad ℝ L X).comp (ad ℝ L Y)) = 0
  rw [hcomp, map_zero]

variable [LieAlgebra.IsSemisimple ℝ L]

/-- A Cartan involution preserves each original minimal nonzero ideal.

Blueprint: unitary_shimura.cartan_involution_ideals
-/
theorem cartanInvolution_mem_ideal_iff_of_isAtom
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (I : LieIdeal ℝ L) (hI : IsAtom I) (X : L) : θ X ∈ I ↔ X ∈ I := by
  let J := idealOrderIso θ I
  have hJ : IsAtom J := ((idealOrderIso θ).isAtom_iff I).mpr hI
  have heq : J = I := by
    by_contra hne
    have hd : Disjoint I J := hI.disjoint_of_ne hJ (fun he ↦ hne he.symm)
    obtain ⟨Y, hY, hneY⟩ : ∃ Y : L, Y ∈ I ∧ Y ≠ 0 := by
      by_contra! hn
      apply hI.ne_bot
      ext Y
      exact ⟨fun hY ↦ hn Y hY, fun hY ↦ hY ▸ I.zero_mem⟩
    have hθY : θ Y ∈ J := by
      change θ.symm (θ Y) ∈ I
      simpa only [θ.symm_apply_apply] using hY
    have hz := killingForm_eq_zero_of_disjoint_ideals I J hd Y (θ Y) hY hθY
    have hp := hθ.2 Y hneY
    change 0 < -killingForm ℝ L Y (θ Y) at hp
    rw [hz, neg_zero] at hp
    exact (lt_irrefl 0) hp
  have hpres (Y : L) (hY : Y ∈ I) : θ Y ∈ I := by
    rw [← heq]
    change θ.symm (θ Y) ∈ I
    simpa only [θ.symm_apply_apply] using hY
  constructor
  · intro hx
    simpa only [hθ.1 X] using hpres (θ X) hx
  · exact hpres X

/-- Every ideal of the original semisimple algebra is preserved, since
it is the sum of its original simple ideals.

Blueprint: unitary_shimura.cartan_involution_ideals
-/
theorem cartanInvolution_mem_ideal_iff
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (I : LieIdeal ℝ L) (X : L) : θ X ∈ I ↔ X ∈ I := by
  obtain ⟨S, hS, heq⟩ := (LieAlgebra.IsSemisimple.booleanGenerators ℝ L).atomistic I
    (by rw [LieAlgebra.IsSemisimple.sSup_atoms_eq_top]; exact le_top)
  have hle : I ≤ I.comap θ.toLieHom := by
    calc
      I = sSup S := heq
      _ ≤ I.comap θ.toLieHom := by
        apply sSup_le
        intro J hJ Y hY
        have hJI : J ≤ I := by rw [heq]; exact le_sSup hJ
        exact hJI ((cartanInvolution_mem_ideal_iff_of_isAtom θ hθ J (hS hJ) Y).mpr hY)
  constructor
  · intro hx
    simpa only [LieIdeal.mem_comap, LieEquiv.coe_toLieHom, hθ.1 X] using hle hx
  · intro hx
    exact hle hx

/-- Every original ideal has nondegenerate intrinsic Killing form.

Blueprint: unitary_shimura.cartan_involution_ideals
-/
theorem isKilling_ideal (I : LieIdeal ℝ L) : IsKilling ℝ I := by
  let : HasCentralRadical ℝ L := hasCentralRadical_of_radical_le ℝ L (by
    rw [radical_eq_bot]
    exact bot_le)
  apply isKilling_ideal_of_disjoint_center I
  rw [center_eq_bot]
  exact disjoint_bot_right

/-- Restriction to an original ideal is the actual restriction of the
same automorphism and is Cartan for the intrinsic ideal Killing form.

Blueprint: unitary_shimura.cartan_involution_ideals
-/
theorem exists_cartanInvolution_ideal
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ) (I : LieIdeal ℝ L) :
    let : IsKilling ℝ I := isKilling_ideal I
    ∃ θI : I ≃ₗ⁅ℝ⁆ I, (∀ X : I, (θI X : L) = θ (X : L)) ∧
      IsCartanInvolution θI := by
  let : IsKilling ℝ I := isKilling_ideal I
  let θI : I ≃ₗ⁅ℝ⁆ I :=
    { toFun := fun X ↦ ⟨θ X, (cartanInvolution_mem_ideal_iff θ hθ I X).mpr X.property⟩
      invFun := fun X ↦ ⟨θ X, (cartanInvolution_mem_ideal_iff θ hθ I X).mpr X.property⟩
      left_inv := fun X ↦ Subtype.ext (hθ.1 X)
      right_inv := fun X ↦ Subtype.ext (hθ.1 X)
      map_add' := fun X Y ↦ Subtype.ext (θ.map_add X Y)
      map_smul' := fun c X ↦ Subtype.ext (θ.map_smul c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (θ.map_lie X Y) }
  refine ⟨θI, fun _ ↦ rfl, ?_, ?_⟩
  · intro X
    exact Subtype.ext (hθ.1 X)
  · intro X hX
    change 0 < -killingForm ℝ I X (θI X)
    rw [LieIdeal.killingForm_eq]
    exact hθ.2 (X : L) (fun he ↦ hX (Subtype.ext he))

end Langlands.RealCoveringGroups
