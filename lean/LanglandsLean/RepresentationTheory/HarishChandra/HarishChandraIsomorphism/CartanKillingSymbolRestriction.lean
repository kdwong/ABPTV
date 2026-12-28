import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.InvariantSymbolRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.SmoothSymmetricPower
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.CartanKillingProjection

/-! # Restriction of compact invariants in the Cartan decomposition -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Evaluations from a real form meeting each compact orbit separate
the compact-invariant tensors on its complexification.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem injOn_symmetricPower_restriction_of_real_orbits
    {K X Y P H : Type*} [Group K] [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]
    (B : LinearMap.BilinForm ℝ X) (hB : B.Nondegenerate)
    (e : (ℂ ⊗[ℝ] X) ≃ₗ[ℂ] P) (j : Y → X) (c : Y → Module.Dual ℂ H)
    (p : P →ₗ[ℂ] H)
    (hp : ∀ y v, c y (p (e v)) = B.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] j y) v)
    (r : K → X →ₗ[ℝ] X) (hr : ∀ k x y, B (r k x) (r k y) = B x y)
    (s : Representation ℂ K P) (hs : ∀ k v, s k (e v) = e ((r k).baseChange ℂ v))
    (horbit : ∀ x, ∃ k y, r k x = j y)
    (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n P))
    (hR : ∀ k (v : Fin n → P), R k (SymmetricPower.tprod ℂ v) =
      SymmetricPower.tprod ℂ (s k ∘ v))
    (Q : Sym[ℂ]^n P →ₗ[ℂ] Sym[ℂ]^n H)
    (hQ : ∀ v : Fin n → P, Q (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (p ∘ v)) :
    Set.InjOn Q {a | ∀ k, R k a = a} := by
  classical
  obtain ⟨E, hE, hsep, hcov⟩ := exists_complexified_symbol_evaluation B hB n
  obtain ⟨T, hT, hTi⟩ := exists_symmetricPower_linearEquiv e n
  obtain ⟨F, hF, _⟩ := exists_symmetricPower_diagonal_evaluation (V := H) n
  let L (x : X) := (E x).comp T.symm.toLinearMap
  apply injOn_linearMap_of_orbit_evaluations (fun k x ↦ r k x) R j L (fun y ↦ F (c y)) Q
    ?_ ?_ ?_ horbit
  · intro a ha
    apply T.symm.injective
    rw [map_zero]
    exact hsep _ ha
  · intro k x a
    obtain ⟨S, hS, _⟩ := existsUnique_symmetricPower_map ((r k).baseChange ℂ) n
    have hEq : T.toLinearMap.comp S = (R k).comp T.toLinearMap := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) (ℂ ⊗[ℝ] X))
      intro v
      change T (S (SymmetricPower.tprod ℂ v)) = R k (T (SymmetricPower.tprod ℂ v))
      rw [hS, hT, hT, hR]
      congr 1
      funext i
      exact (hs k (v i)).symm
    have hEq' : T.symm (R k a) = S (T.symm a) := by
      apply T.injective
      rw [T.apply_symm_apply]
      have h := LinearMap.congr_fun hEq (T.symm a)
      change T (S (T.symm a)) = R k (T (T.symm a)) at h
      rw [T.apply_symm_apply] at h
      exact h.symm
    change E (r k x) (T.symm (R k a)) = E x (T.symm a)
    rw [hEq']
    exact hcov (r k) (hr k) S hS x (T.symm a)
  · intro y a
    have he : (F (c y)).comp Q = L (j y) := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) P)
      intro v
      change F (c y) (Q (SymmetricPower.tprod ℂ v)) =
        E (j y) (T.symm (SymmetricPower.tprod ℂ v))
      rw [hQ, hF, hTi, hE]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Function.comp_apply, e.apply_symm_apply] using hp y (e.symm (v i))
    exact LinearMap.congr_fun he a

open LieAlgebra LieModule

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
