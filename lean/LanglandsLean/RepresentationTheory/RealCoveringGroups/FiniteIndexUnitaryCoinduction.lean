import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedCosetCoordinates
import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The finite-index unitary realization of the original coinduced carrier

The representation is the existing equivariant-function coinduction.
Its original coset evaluation equivalence is composed with the existing
finite Hilbert-sum equivalence. Inducing unitarity makes each original
coset inner product independent of its representative. Original right
translation permutes these cosets and therefore preserves the inner
product. Its actual conjugate operators are bounded isometries.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original finite-index coinduction of a unitary representation
has its actual unitary Hilbert realization, with literal evaluation at
the inverse original left-coset representatives.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finiteIndex_unitary_coinduced_realization
    {G W : Type*} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (H : Subgroup G) [H.FiniteIndex]
    (τ : ContRepresentation ℂ H W)
    (hτ : ∀ (h : H) (v w : W), inner ℂ (τ h v) (τ h w) = inner ℂ v w) :
    let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    let U := PiLp 2 (fun _ : G ⧸ H ↦ W)
    ∃ (σ : ContRepresentation ℂ G U)
      (e : Representation.Equiv (Representation.coind H.subtype τ.toRepresentation)
        σ.toRepresentation),
      (∀ (f : Representation.coindV H.subtype τ.toRepresentation) (q : G ⧸ H),
        e f q = f.val q.out⁻¹) ∧
      ∀ (g : G) (v w : U), inner ℂ (σ g v) (σ g w) = inner ℂ v w := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  dsimp only
  let Q := G ⧸ H
  let U := PiLp 2 (fun _ : Q ↦ W)
  let V := Representation.coindV H.subtype τ.toRepresentation
  let ρ := Representation.coind H.subtype τ.toRepresentation
  obtain ⟨e₀, he₀⟩ := exists_coinduced_inverse_coset_coordinates H τ.toRepresentation
  let e : V ≃ₗ[ℂ] U := e₀.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Q ↦ W)).symm.toLinearEquiv
  have he (f : V) (q : Q) : e f q = f.val q.out⁻¹ := he₀ f q
  let β : Representation ℂ G U := e.conjRingEquiv.toMonoidHom.comp ρ
  have hβe (g : G) (f : V) : β g (e f) = e (ρ g f) := by
    change e (ρ g (e.symm (e f))) = e (ρ g f)
    rw [e.symm_apply_apply]
  have hcoset (f z : V) (x y : G) (hxy : QuotientGroup.leftRel H x y) :
      inner ℂ (f.val x⁻¹) (z.val x⁻¹) = inner ℂ (f.val y⁻¹) (z.val y⁻¹) := by
    let h : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
    have hy : y = x * (h : G) := by simp [h]
    have hf : f.val y⁻¹ = τ h⁻¹ (f.val x⁻¹) := by
      rw [hy, mul_inv_rev]
      exact f.property h⁻¹ x⁻¹
    have hz : z.val y⁻¹ = τ h⁻¹ (z.val x⁻¹) := by
      rw [hy, mul_inv_rev]
      exact z.property h⁻¹ x⁻¹
    rw [hf, hz, hτ]
  have hβinner (g : G) (v w : U) :
      inner ℂ (β g v) (β g w) = inner ℂ v w := by
    obtain ⟨f, rfl⟩ := e.surjective v
    obtain ⟨z, rfl⟩ := e.surjective w
    rw [hβe, hβe, PiLp.inner_apply, PiLp.inner_apply]
    simp only [he]
    let p : Q ≃ Q := MulAction.toPerm (g⁻¹ : G)
    let c : Q → ℂ := fun q ↦ inner ℂ (f.val q.out⁻¹) (z.val q.out⁻¹)
    have htranslate (q : Q) :
        inner ℂ ((ρ g f).val q.out⁻¹) ((ρ g z).val q.out⁻¹) = c (p q) := by
      have hmk : (QuotientGroup.mk (g⁻¹ * q.out) : Q) = p q := by
        change g⁻¹ • (QuotientGroup.mk q.out : Q) = g⁻¹ • q
        rw [Quotient.out_eq]
      have hrel : QuotientGroup.leftRel H (g⁻¹ * q.out) (p q).out :=
        Quotient.exact (hmk.trans (Quotient.out_eq (p q)).symm)
      have h := hcoset f z (g⁻¹ * q.out) (p q).out hrel
      change inner ℂ (f.val (q.out⁻¹ * g)) (z.val (q.out⁻¹ * g)) = _
      simpa only [c, mul_inv_rev, inv_inv] using h
    exact (Finset.sum_congr rfl fun q _ ↦ htranslate q).trans (Equiv.sum_comp p c)
  have hβnorm (g : G) (v : U) : ‖β g v‖ = ‖v‖ := by
    have hsq : ‖β g v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hβinner]
    nlinarith [norm_nonneg (β g v), norm_nonneg v]
  let T : G → U →L[ℂ] U := fun g ↦ (β g).mkContinuous 1 (fun v ↦ by
    rw [hβnorm, one_mul])
  let σ : ContRepresentation ℂ G U := ⟨{
    toFun := T
    map_one' := by
      ext v
      change β 1 v = v
      rw [map_one]
      rfl
    map_mul' := fun g h ↦ by
      ext v
      change β (g * h) v = β g (β h v)
      rw [map_mul]
      rfl }⟩
  let E : Representation.Equiv ρ σ.toRepresentation := Representation.Equiv.mk e (fun g ↦ by
    ext f
    change e (ρ g f) = β g (e f)
    exact (hβe g f).symm)
  refine ⟨σ, E, ?_, ?_⟩
  · intro f q
    exact he f q
  · intro g v w
    exact hβinner g v w

end Langlands.RealCoveringGroups
