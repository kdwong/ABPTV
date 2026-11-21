import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import Mathlib.RepresentationTheory.Maschke

/-! # Conjugacy of constituents of the restricted covered Cartan coefficient -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Suppose each ambient conjugation lifts to the factor Cartan. Any
two irreducible constituents of the pulled-back ambient coefficient
are equivalent after composition with one of the lifted automorphisms.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_equiv_factorCartan_constituents_of_lifted_conj
    {E N U V W : Type*} [Group E] [Group N] [Finite N]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (q : N →* E) (e : E → N ≃* N)
    (he : ∀ x n, q (e x n) = x⁻¹ * q n * x)
    (ρ : Representation ℂ E V) [IsIrreducible ρ]
    (τ : Representation ℂ N U) [IsIrreducible τ]
    (σ : Representation ℂ N W) [IsIrreducible σ]
    (f : IntertwiningMap τ (ρ.comp q)) (hf : Function.Injective f)
    (g : IntertwiningMap σ (ρ.comp q)) (hg : Function.Injective g) :
    ∃ x : E, Nonempty (Representation.Equiv (τ.comp (e x).toMonoidHom) σ) := by
  classical
  let ρN := ρ.comp q
  let g₀ := IntertwiningMap.equivLinearMapAsModule σ ρN g
  have hg₀ : Function.Injective g₀ := hg
  obtain ⟨p₀, hp₀⟩ := MonoidAlgebra.exists_leftInverse_of_injective g₀
    (LinearMap.ker_eq_bot.mpr hg₀)
  let p := (IntertwiningMap.equivLinearMapAsModule ρN σ).symm p₀
  have hp (v : W) : p (g v) = v := DFunLike.congr_fun hp₀ v
  let T (x : E) : IntertwiningMap (τ.comp (e x).toMonoidHom) σ :=
    ⟨p.toLinearMap.comp ((ρ x).comp f.toLinearMap), fun n ↦ by
      apply LinearMap.ext
      intro u
      change p (ρ x (f (τ (e x n) u))) = σ n (p (ρ x (f u)))
      rw [f.isIntertwining, ← p.isIntertwining]
      change p (ρ x (ρ (q (e x n)) (f u))) =
        p (ρ (q n) (ρ x (f u)))
      rw [he]
      have hx : x * (x⁻¹ * q n * x) = q n * x := by
        calc
          _ = (x * x⁻¹) * q n * x := by simp only [mul_assoc]
          _ = _ := by rw [mul_inv_cancel, one_mul]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hx]⟩
  have hT : ∃ x, T x ≠ 0 := by
    by_contra! hall
    let P : Subrepresentation ρ :=
      ⟨⨅ x : E, LinearMap.ker (p.toLinearMap.comp (ρ x)), fun a v hv ↦ by
        rw [Submodule.mem_iInf] at hv ⊢
        intro x
        change p (ρ x (ρ a v)) = 0
        rw [← Module.End.mul_apply, ← map_mul]
        exact hv (x * a)⟩
    have hP (v : V) : v ∈ P ↔ ∀ x, p (ρ x v) = 0 := by
      change v ∈ (⨅ x : E, LinearMap.ker (p.toLinearMap.comp (ρ x))) ↔ _
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
        IntertwiningMap.toLinearMap_apply]
    let : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) τ.asModule
    let : Nontrivial U := τ.asModuleEquiv.symm.toEquiv.nontrivial
    let : Nontrivial σ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) σ.asModule
    let : Nontrivial W := σ.asModuleEquiv.symm.toEquiv.nontrivial
    rcases eq_bot_or_eq_top P with h | h
    · obtain ⟨u, hu⟩ := exists_ne (0 : U)
      have hmem : f u ∈ P := (hP _).mpr fun x ↦ DFunLike.congr_fun (hall x) u
      rw [h] at hmem
      exact hu (hf (hmem.trans f.map_zero.symm))
    · obtain ⟨v, hv⟩ := exists_ne (0 : W)
      have hmem : g v ∈ P := h.symm ▸ (show g v ∈ (⊤ : Subrepresentation ρ) from trivial)
      have hpv := (hP _).mp hmem 1
      rw [map_one, Module.End.one_apply, hp] at hpv
      exact hv hpv
  obtain ⟨x, hx⟩ := hT
  let : IsIrreducible (τ.comp (e x).toMonoidHom) :=
    (irreducible_comp_surjective_iff (e x).toMonoidHom (e x).surjective τ).mpr inferInstance
  exact ⟨x, ⟨(T x).ofBijective ((IsIrreducible.bijective_or_eq_zero _).resolve_right hx)⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- On a finite covered compact Cartan, a subgroup containing the
distinguished kernel element is normal if the base is abelian.
Any two irreducible constituents of the restricted irreducible
ambient coefficient are related by ambient Cartan conjugation.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_equiv_coveredCartan_constituents_of_conj
    {G E U V W : Type*} [Group G] [Group E] [Finite E]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (D : RealCoveringGroup.AlgebraicDoubleCover G E) (hc : ∀ x y : G, Commute x y)
    (N : Subgroup E) (hz : D.z ∈ N)
    (ρ : Representation ℂ E V) [IsIrreducible ρ]
    (τ : Representation ℂ N U) [IsIrreducible τ]
    (σ : Representation ℂ N W) [IsIrreducible σ]
    (f : IntertwiningMap τ (ρ.comp N.subtype)) (hf : Function.Injective f)
    (g : IntertwiningMap σ (ρ.comp N.subtype)) (hg : Function.Injective g) :
    ∃ (x : E) (e : N ≃* N), (∀ n : N, (e n : E) = x⁻¹ * (n : E) * x) ∧
      Nonempty (Representation.Equiv (τ.comp e.toMonoidHom) σ) := by
  classical
  have hn (x n : E) (hn : n ∈ N) : x * n * x⁻¹ ∈ N := by
    let k := x * n * x⁻¹ * n⁻¹
    have hk : D.proj k = 1 := by
      simp only [k, map_mul, map_inv, (hc (D.proj x) (D.proj n)).eq]
      rw [mul_assoc (D.proj n), mul_inv_cancel, mul_one, mul_inv_cancel]
    have hkn : k ∈ N := by
      rcases (D.kernel_iff k).mp hk with h | h
      · rw [h]; exact N.one_mem
      · exact h.symm ▸ hz
    have hknn : k * n = x * n * x⁻¹ := by simp [k, mul_assoc]
    exact hknn ▸ N.mul_mem hkn hn
  let c (x : E) : N →* N :=
    ((MulAut.conj x⁻¹).toMonoidHom.comp N.subtype).codRestrict N (fun n ↦ hn _ n n.property)
  have hc' (x : E) (n : N) : (c x n : E) = x⁻¹ * (n : E) * x := by
    change x⁻¹ * (n : E) * (x⁻¹)⁻¹ = _
    rw [inv_inv]
  let e (x : E) : N ≃* N :=
    { c x with
      invFun := c x⁻¹
      left_inv := fun n ↦ Subtype.ext (by
        change (c x⁻¹ (c x n) : E) = n
        rw [hc', hc']
        simp [mul_assoc])
      right_inv := fun n ↦ Subtype.ext (by
        change (c x (c x⁻¹ n) : E) = n
        rw [hc', hc']
        simp [mul_assoc]) }
  have he (x : E) (n : N) : (e x n : E) = x⁻¹ * (n : E) * x := hc' x n
  obtain ⟨x, h⟩ :=
    exists_equiv_factorCartan_constituents_of_lifted_conj N.subtype e he ρ τ σ f hf g hg
  exact ⟨x, e x, he x, h⟩

end Langlands.RealCoveringGroups
