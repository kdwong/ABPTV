import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedComplement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Bilinear forms on homogeneous symmetric powers

The averaged tensor pairing gives the perfect pairing induced by a
nondegenerate form. It preserves adjointness of linear maps and
skew-adjointness of the sum of the actions on the tensor factors.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- A nondegenerate bilinear form induces a perfect pairing on each symmetric power.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_symmetricPower_perfect_pairing
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate) (n : ℕ) :
    ∃ E : Sym[ℂ]^n V ≃ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n V),
      ∀ x y : Fin n → V,
        E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
          (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)) := by
  let S := Sym[ℂ]^n V
  let : Module.Finite ℂ S := Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin n) V)
    (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin n) V))
  obtain ⟨P, hP, hsep⟩ := exists_symmetricPower_dual_pairing (V := V) n
  obtain ⟨A, hA, _⟩ := exists_symmetricPower_linearEquiv (B.toDual hB) n
  let Q : S →ₗ[ℂ] Module.Dual ℂ S := (P.comp A.toLinearMap).flip
  have hQinj : Function.Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro s hs
    change Q s = 0 at hs
    apply hsep
    intro f
    obtain ⟨y, rfl⟩ := A.surjective f
    exact DFunLike.congr_fun hs y
  let E := Q.linearEquivOfInjective hQinj Subspace.dual_finrank_eq.symm
  refine ⟨E, fun x y ↦ ?_⟩
  change P (A (SymmetricPower.tprod ℂ y)) (SymmetricPower.tprod ℂ x) = _
  rw [hA, hP]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The action of a skew-adjoint endomorphism on the factors of a symmetric power is skew-adjoint.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem symmetricPower_perfect_pairing_skew
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (n : ℕ)
    (E : Sym[ℂ]^n V →ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n V))
    (hE : ∀ x y : Fin n → V, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
      (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)))
    (T : Module.End ℂ V) (hT : ∀ x y, B (T x) y = -B x (T y))
    (D : Module.End ℂ (Sym[ℂ]^n V))
    (hD : ∀ x : Fin n → V, D (SymmetricPower.tprod ℂ x) =
      ∑ i, SymmetricPower.tprod ℂ (Function.update x i (T (x i))))
    (s t : Sym[ℂ]^n V) : E (D s) t = -E s (D t) := by
  classical
  let S := Sym[ℂ]^n V
  let L : S →ₗ[ℂ] Module.Dual ℂ S := E.comp D
  let R : S →ₗ[ℂ] Module.Dual ℂ S := -((LinearMap.lcomp ℂ ℂ D).comp E)
  have hEq : L = R := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro x
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro y
    change E (D (SymmetricPower.tprod ℂ x)) (SymmetricPower.tprod ℂ y) =
      -E (SymmetricPower.tprod ℂ x) (D (SymmetricPower.tprod ℂ y))
    simp only [hD, map_sum, LinearMap.sum_apply, hE]
    let c := (n.factorial : ℂ)⁻¹
    let p (e : Equiv.Perm (Fin n)) (i : Fin n) :=
      ∏ j, B (y j) ((Function.update x i (T (x i))) (e j))
    let q (e : Equiv.Perm (Fin n)) (i : Fin n) :=
      ∏ j, B ((Function.update y i (T (y i))) j) (x (e j))
    change (∑ i, c * ∑ e, p e i) = -(∑ i, c * ∑ e, q e i)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_neg]
    congr 1
    calc
      (∑ i, ∑ e, p e i) = ∑ e, ∑ i, p e i := Finset.sum_comm
      _ = ∑ e, ∑ i, -q e i := by
        apply Finset.sum_congr rfl
        intro e _
        have hterm (i : Fin n) : p e (e i) = -q e i := by
          let f (j : Fin n) := B (y j) (x (e j))
          have hp : (fun j ↦ B (y j) ((Function.update x (e i) (T (x (e i)))) (e j))) =
              Function.update f i (B (y i) (T (x (e i)))) := by
            funext j
            by_cases hj : j = i
            · subst j
              rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (e.injective.ne hj), Function.update_of_ne hj]
          have hq : (fun j ↦ B ((Function.update y i (T (y i))) j) (x (e j))) =
              Function.update f i (B (T (y i)) (x (e i))) := by
            funext j
            by_cases hj : j = i
            · subst j
              rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          change (∏ j, B (y j) ((Function.update x (e i) (T (x (e i)))) (e j))) =
            -(∏ j, B ((Function.update y i (T (y i))) j) (x (e j)))
          rw [hp, hq, Finset.prod_update_of_mem (Finset.mem_univ i),
            Finset.prod_update_of_mem (Finset.mem_univ i), hT, neg_mul, neg_neg]
        exact (Fintype.sum_equiv e (fun i ↦ -q e i) (p e) fun i ↦ (hterm i).symm).symm
      _ = -(∑ i, ∑ e, q e i) := by
        simp_rw [Finset.sum_neg_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq s) t

/-- The symmetric powers of adjoint linear maps are adjoint for the induced pairings.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem symmetricPower_pairing_projection
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B : LinearMap.BilinForm ℂ V) (C : LinearMap.BilinForm ℂ W)
    (π : V →ₗ[ℂ] W) (j : W →ₗ[ℂ] V) (hπ : ∀ y x, C y (π x) = B (j y) x)
    (n : ℕ)
    (E : Sym[ℂ]^n V →ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n V))
    (F : Sym[ℂ]^n W →ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n W))
    (hE : ∀ x y : Fin n → V, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
      (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)))
    (hF : ∀ x y : Fin n → W, F (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
      (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, C (y i) (x (e i)))
    (A : Sym[ℂ]^n V →ₗ[ℂ] Sym[ℂ]^n W)
    (J : Sym[ℂ]^n W →ₗ[ℂ] Sym[ℂ]^n V)
    (hA : ∀ x : Fin n → V, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (π ∘ x))
    (hJ : ∀ y : Fin n → W, J (SymmetricPower.tprod ℂ y) = SymmetricPower.tprod ℂ (j ∘ y))
    (s : Sym[ℂ]^n V) (t : Sym[ℂ]^n W) : F (A s) t = E s (J t) := by
  have h : F.comp A = (LinearMap.lcomp ℂ ℂ J).comp E := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro x
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) W)
    intro y
    change F (A (SymmetricPower.tprod ℂ x)) (SymmetricPower.tprod ℂ y) =
      E (SymmetricPower.tprod ℂ x) (J (SymmetricPower.tprod ℂ y))
    rw [hA, hJ, hE, hF]
    simp only [Function.comp_apply, hπ]
  exact DFunLike.congr_fun (DFunLike.congr_fun h s) t

/-- The pairing on diagonal powers is the corresponding power of the original pairing.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem symmetricPower_pairing_diagonal
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (n : ℕ)
    (E : Sym[ℂ]^n V →ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n V))
    (hE : ∀ x y : Fin n → V, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
      (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)))
    (x y : V) :
    E (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)) (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ y)) =
      B y x ^ n := by
  rw [hE]
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_perm,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Linear functionals on the symmetric power are determined by diagonal powers.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem symmetricPower_dual_eq_of_diagonal
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {n : ℕ} (φ ψ : Module.Dual ℂ (Sym[ℂ]^n V))
    (h : ∀ x : V, φ (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)) =
      ψ (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x))) : φ = ψ := by
  let b := Module.finBasis ℂ V
  let L : Submodule ℤ V := ⊤
  have hle : Submodule.span ℂ {s : Sym[ℂ]^n V | ∃ v ∈ L,
      s = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v)} ≤ LinearMap.ker (φ - ψ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    change (φ - ψ) (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)) = 0
    rw [LinearMap.sub_apply, h x, sub_self]
  rw [span_symmetricPower_diagonal_of_integer_submodule L b (fun _ ↦ Submodule.mem_top) n] at hle
  apply sub_eq_zero.mp
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp hle)

end Langlands.RealCoveringGroups
