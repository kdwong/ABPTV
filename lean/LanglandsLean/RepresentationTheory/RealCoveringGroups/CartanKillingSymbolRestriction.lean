import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanSymbolRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanKillingProjection

/-! # Restriction of compact invariants in the Cartan decomposition -/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {L K : Type*} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]
  [LieAlgebra.IsSemisimple ℝ L] [Group K]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Real adjoint orbits meeting the split Cartan separate compact-invariant
symbols via the homogeneous Killing-adjoint Cartan projection.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem injOn_symmetricPower_cartanRestriction_of_real_adjoint_orbits
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (a : LieSubalgebra ℝ L) (ha : ∀ Y : a, θ (Y : L) = -(Y : L))
    (π : (ℂ ⊗[ℝ] L) →ₗ[ℂ] complexifiedLieSubalgebra a)
    (hπ : ∀ (Y : complexifiedLieSubalgebra a) (X : ℂ ⊗[ℝ] L),
      killingForm ℂ (ℂ ⊗[ℝ] L) (Y : ℂ ⊗[ℝ] L) (π X : ℂ ⊗[ℝ] L) =
        killingForm ℂ (ℂ ⊗[ℝ] L) (Y : ℂ ⊗[ℝ] L) X)
    (r : K → L ≃ₗ⁅ℝ⁆ L) (hr : ∀ t X, θ (r t X) = r t (θ X))
    (horbit : ∀ X : L, θ X = -X → ∃ t : K, r t X ∈ a)
    (n : ℕ) :
    let P₀ := Module.End.eigenspace θ.toLinearMap (-1)
    let P := P₀.baseChange ℂ
    ∀ (s : Representation ℂ K P),
      (∀ t (x : P), (s t x : ℂ ⊗[ℝ] L) = ((r t).toLinearMap.baseChange ℂ) (x : ℂ ⊗[ℝ] L)) →
    ∀ (R : Representation ℂ K (Sym[ℂ]^n P)),
      (∀ t (v : Fin n → P), R t (SymmetricPower.tprod ℂ v) =
        SymmetricPower.tprod ℂ (s t ∘ v)) →
    ∀ (B : Sym[ℂ]^n P →ₗ[ℂ] Sym[ℂ]^n (complexifiedLieSubalgebra a)),
      (∀ v : Fin n → P, B (SymmetricPower.tprod ℂ v) =
        SymmetricPower.tprod ℂ ((π.comp P.subtype) ∘ v)) →
      Set.InjOn B {v | ∀ t, R t v = v} := by
  classical
  intro P₀ P s hs R hR B hB
  let g := ℂ ⊗[ℝ] L
  let h := complexifiedLieSubalgebra a
  let b := (killingForm ℝ L).restrict P₀
  have hb_pos (x : P₀) (hx : x ≠ 0) : 0 < b x x :=
    hθ.killingForm_pos x.property (Subtype.coe_injective.ne hx)
  have hb : b.Nondegenerate :=
    ⟨fun x hx ↦ by by_contra hn; exact (ne_of_gt (hb_pos x hn)) (hx x),
     fun x hx ↦ by by_contra hn; exact (ne_of_gt (hb_pos x hn)) (hx x)⟩
  let e : (ℂ ⊗[ℝ] P₀) ≃ₗ[ℂ] P := submoduleBaseChangeEquiv P₀
  let j (Y : a) : P₀ := ⟨Y, by
    rw [Module.End.mem_eigenspace_iff, neg_one_smul]
    change θ (Y : L) = -(Y : L)
    exact ha Y⟩
  let jC (Y : a) : h := ⟨1 ⊗ₜ[ℝ] (Y : L), 1 ⊗ₜ[ℝ] Y, rfl⟩
  let c (Y : a) : Module.Dual ℂ h := ((killingForm ℂ g).restrict h.toSubmodule) (jC Y)
  let r₀ (t : K) : Module.End ℝ P₀ := (r t).toLinearMap.restrict (by
    intro X hX
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hX ⊢
    change θ (r t X) = -r t X
    rw [hr, show θ X = -X from hX, map_neg])
  refine injOn_symmetricPower_restriction_of_real_orbits b hb e j c (π.comp P.subtype)
    ?_ r₀ ?_ s ?_ ?_ n R hR B hB
  · intro Y v
    have hform : killingForm ℂ g = (killingForm ℝ L).baseChange ℂ :=
      traceForm_baseChange ℝ L L ℂ
    change killingForm ℂ g (1 ⊗ₜ[ℝ] (Y : L)) (π (e v : g) : g) =
      b.baseChange ℂ (1 ⊗ₜ[ℝ] j Y) v
    rw [← show (jC Y : g) = 1 ⊗ₜ[ℝ] (Y : L) from rfl, hπ, hform]
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.coe_zero]
    | tmul z X =>
      change (killingForm ℝ L).baseChange ℂ (1 ⊗ₜ[ℝ] (Y : L)) (z ⊗ₜ[ℝ] (X : L)) =
        b.baseChange ℂ (1 ⊗ₜ[ℝ] j Y) (z ⊗ₜ[ℝ] X)
      rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
      rfl
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  · intro t x y
    exact LieAlgebra.killingForm_of_equiv_apply (r t) (x : L) (y : L)
  · intro t v
    apply Subtype.ext
    rw [hs]
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.coe_zero]
    | tmul z x =>
      change (r t).toLinearMap.baseChange ℂ (z ⊗ₜ[ℝ] (x : L)) =
        ((e ((r₀ t).baseChange ℂ (z ⊗ₜ[ℝ] x))) : g)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      rfl
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  · intro X
    have hX : θ (X : L) = -(X : L) := by
      have h := X.property
      rw [Module.End.mem_eigenspace_iff, neg_one_smul] at h
      exact h
    obtain ⟨t, ht⟩ := horbit (X : L) hX
    exact ⟨t, ⟨r t (X : L), ht⟩, rfl⟩

end Langlands.RealCoveringGroups
