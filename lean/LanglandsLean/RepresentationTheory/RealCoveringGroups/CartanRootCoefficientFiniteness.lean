import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Finiteness over the coefficients of a split polynomial

The root linear forms generate the symmetric algebra of a Cartan
subalgebra of a semisimple Lie algebra after identification by the
Killing form. Their product polynomial gives module finiteness over
the coefficient subalgebra.
-/

open scoped Polynomial BigOperators

namespace Langlands.RealCoveringGroups

/-- If finitely many roots of a split polynomial generate an algebra,
the algebra is a finite module over any subalgebra containing the
coefficients of that polynomial.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem finite_of_adjoin_roots_and_mem_splitPolynomial_coeff
    {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] [Fintype ι]
    (S : Subalgebra k A) (r : ι → A)
    (hgen : Algebra.adjoin k (Set.range r) = ⊤)
    (hcoeff : ∀ n, (∏ i, (Polynomial.X - Polynomial.C (r i))).coeff n ∈ S) :
    Module.Finite S A := by
  classical
  let p : Polynomial A := ∏ i, (Polynomial.X - Polynomial.C (r i))
  let q : Polynomial S :=
    ∑ n ∈ p.support, Polynomial.C (⟨p.coeff n, hcoeff n⟩ : S) * Polynomial.X ^ n
  have hmap : q.map S.val.toRingHom = p := by
    have hcoe (x : S) : S.val.toRingHom x = (x : A) := rfl
    change (Polynomial.mapRingHom S.val.toRingHom) q = p
    dsimp only [q]
    rw [map_sum]
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hcoe, Polynomial.sum] using
      p.sum_C_mul_X_pow_eq
  have hp : p.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (r i))
  have hq : q.Monic := (Function.Injective.monic_map_iff
    (f := S.val.toRingHom) Subtype.val_injective).mpr (hmap.symm ▸ hp)
  have hint (i : ι) : IsIntegral S (r i) := by
    refine ⟨q, hq, ?_⟩
    change q.eval₂ S.val.toRingHom (r i) = 0
    rw [← Polynomial.eval_map, hmap]
    change (∏ j, (Polynomial.X - Polynomial.C (r j))).eval (r i) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let T := Algebra.adjoin S (Set.range r)
  let : Module.Finite S T := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range r)
    (by rintro _ ⟨i, rfl⟩; exact hint i)
  have hT : (⊤ : Subalgebra k A) ≤ T.restrictScalars k := by
    rw [← hgen]
    exact Algebra.adjoin_le (fun _ hx ↦ Algebra.subset_adjoin (R := S) hx)
  exact Module.Finite.of_surjective T.val.toLinearMap
    (fun x ↦ ⟨⟨x, hT (show x ∈ (⊤ : Subalgebra k A) from trivial)⟩, rfl⟩)

/-- The coefficients of the product polynomial of a finite spanning
family in degree one give module finiteness of the symmetric algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem finite_symmetricAlgebra_of_spanning_splitPolynomial_coeff
    {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype ι]
    (S : Subalgebra k (SymmetricAlgebra k V)) (r : ι → V)
    (hspan : Submodule.span k (Set.range r) = ⊤)
    (hcoeff : ∀ n, (∏ i, (Polynomial.X -
      Polynomial.C (SymmetricAlgebra.ι k V (r i)))).coeff n ∈ S) :
    Module.Finite S (SymmetricAlgebra k V) := by
  let j := SymmetricAlgebra.ι k V
  let T := Algebra.adjoin k (Set.range (fun i ↦ j (r i)))
  have h₁ : (⊤ : Submodule k V) ≤ T.toSubmodule.comap j := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hT : T = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using SymmetricAlgebra.induction with
    | algebraMap c => exact T.algebraMap_mem c
    | ι v => exact h₁ (show v ∈ (⊤ : Submodule k V) from Submodule.mem_top)
    | mul x y hx hy => exact T.mul_mem hx hy
    | add x y hx hy => exact T.add_mem hx hy
  exact finite_of_adjoin_roots_and_mem_splitPolynomial_coeff S (fun i ↦ j (r i)) hT hcoeff

end Langlands.RealCoveringGroups
