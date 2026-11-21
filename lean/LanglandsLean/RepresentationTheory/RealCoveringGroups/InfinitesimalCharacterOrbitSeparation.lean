import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Separation of finite orbits of algebra characters

The invariant algebra separates the finite orbits of characters with
values in the coefficient field. This applies to the comparison of
infinitesimal characters once the Harish–Chandra image contains the
Weyl invariants.

Home node: `unitary_shimura.infinitesimal_character`.
-/

namespace Langlands.RealCoveringGroups

/-- Invariants under a finite group of algebra automorphisms separate the
orbits of algebra characters with values in the coefficient field. -/
theorem exists_algHom_eq_comp_of_eq_on_invariants
    {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A] [Group Γ] [Fintype Γ]
    (σ : Γ →* (A ≃ₐ[k] A)) (χ ψ : A →ₐ[k] k)
    (h : ∀ a : A, (∀ w : Γ, σ w a = a) → χ a = ψ a) :
    ∃ w : Γ, χ = ψ.comp (σ w).toAlgHom := by
  classical
  by_contra hn
  have hne (w : Γ) : χ ≠ ψ.comp (σ w).toAlgHom :=
    fun he ↦ hn ⟨w, he⟩
  have hsep (w : Γ) : ∃ x : A, χ x ≠ ψ (σ w x) := by
    by_contra! he
    exact hne w (AlgHom.ext he)
  choose x hx using hsep
  let q (w : Γ) : A := (x w - algebraMap k A (ψ (σ w (x w)))) *
    algebraMap k A ((χ (x w) - ψ (σ w (x w)))⁻¹)
  let b : A := ∏ w : Γ, q w
  have hχ : χ b = 1 := by
    change χ (∏ w : Γ, q w) = 1
    rw [map_prod]
    apply Finset.prod_eq_one
    intro w _
    simp only [q, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hx w))
  have hψ (w : Γ) : ψ (σ w b) = 0 := by
    change (ψ.comp (σ w).toAlgHom) (∏ v : Γ, q v) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ w)
    simp [q, AlgHom.comp_apply, AlgEquiv.commutes, AlgHom.commutes]
  let a : A := ∏ w : Γ, (1 - σ w b)
  have ha (v : Γ) : σ v a = a := by
    change σ v (∏ w : Γ, (1 - σ w b)) = ∏ w : Γ, (1 - σ w b)
    simp only [map_prod, map_sub, map_one]
    apply Fintype.prod_equiv (Equiv.mulLeft v)
    intro w
    change 1 - σ v (σ w b) = 1 - σ (v * w) b
    rw [map_mul, AlgEquiv.mul_apply]
  have haχ : χ a = 0 := by
    change χ (∏ w : Γ, (1 - σ w b)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : Γ))
    simp [hχ]
  have haψ : ψ a = 1 := by
    change ψ (∏ w : Γ, (1 - σ w b)) = 1
    rw [map_prod]
    apply Finset.prod_eq_one
    intro w _
    simp [hψ w]
  exact zero_ne_one (haχ.symm.trans ((h a ha).trans haψ))

/-- Equality of characters after a homomorphism whose image contains the
invariant algebra forces the two characters into a single orbit. -/
theorem exists_algHom_eq_comp_of_eq_comp_of_invariants_in_range
    {k A Z Γ : Type*} [Field k] [CommRing A] [Algebra k A] [Semiring Z] [Algebra k Z]
    [Group Γ] [Fintype Γ]
    (σ : Γ →* (A ≃ₐ[k] A)) (p : Z →ₐ[k] A) (χ ψ : A →ₐ[k] k)
    (hp : ∀ a : A, (∀ w : Γ, σ w a = a) → ∃ z : Z, p z = a)
    (h : χ.comp p = ψ.comp p) :
    ∃ w : Γ, χ = ψ.comp (σ w).toAlgHom := by
  apply exists_algHom_eq_comp_of_eq_on_invariants σ χ ψ
  intro a ha
  obtain ⟨z, rfl⟩ := hp a ha
  exact AlgHom.congr_fun h z


end Langlands.RealCoveringGroups
