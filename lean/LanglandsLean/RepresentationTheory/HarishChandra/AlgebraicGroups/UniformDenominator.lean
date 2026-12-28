import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.IdentityCotangent

/-! # A common open set for families stable under derivations -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Orbit

/-- A common annihilator congruent to one at a character.

Blueprint: harish_chandra.uniform_denominator
-/
theorem intersection_denominator {A : Type*} [CommRing A] [Algebra ℂ A]
    [IsNoetherianRing A] (u : A →ₐ[ℂ] ℂ) :
    ∃ t : A, u t = 1 ∧ ∀ a : A, (∀ n : ℕ, a ∈ RingHom.ker u ^ (n+1)) → t*a = 0 := by
  let m := RingHom.ker u
  let N := (⨅ n : ℕ, m ^ n • ⊤ : Submodule A A)
  have he (k : ℕ) : m ^ k • ⊤ ⊓ N = N :=
    inf_eq_right.mpr (iInf_le (fun n : ℕ ↦ m ^ n • (⊤ : Submodule A A)) k)
  obtain ⟨k,hk⟩ := m.exists_pow_inf_eq_pow_smul N
  have hh := hk (k+1) k.le_succ
  rw [he,he,Nat.add_sub_cancel_left,pow_one] at hh
  obtain ⟨t,ht,h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m N (IsNoetherian.noetherian N) hh.le
  refine ⟨t,?_,fun a ha ↦ h a ?_⟩
  · have hx : u (t-1) = 0 := ht
    rwa [map_sub,map_one,sub_eq_zero] at hx
  rw [Submodule.mem_iInf]
  intro r
  rw [smul_eq_mul,Ideal.mul_top]
  cases r with
  | zero => simp
  | succ r => exact ha r

/-- One open set suffices for every family closed under the chosen derivatives.

Blueprint: harish_chandra.uniform_denominator
-/
theorem uniform_denominator {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
    [IsNoetherianRing A] (u : A →ₐ[ℂ] ℂ) (D : ι → End ℂ A)
    (ht : ∀ x ∈ RingHom.ker u, (∀ i, u (D i x) = 0) → x ∈ RingHom.ker u ^ 2)
    (hd : ∀ i x y, D i (x*y) = D i x * y + x * D i y) :
    ∃ t : A, u t = 1 ∧ ∀ S : Set A, (∀ x ∈ S, u x = 0) →
      (∀ i x, x ∈ S → D i x ∈ S) → ∀ x ∈ S, t*x = 0 := by
  obtain ⟨t,h₁,h⟩ := intersection_denominator u
  refine ⟨t,h₁,fun S hu hs a ha ↦ h a ?_⟩
  let m := RingHom.ker u
  obtain ⟨b,hb,he⟩ := tangent_coefficients u D ht
  let T : End ℂ A := ∑ i, (Algebra.lmul ℂ A (b i)).comp (D i)
  have hT (x) : T x = ∑ i, b i * D i x := by
    unfold T
    rw [LinearMap.sum_apply]
    rfl
  have hm (x y) : T (x*y) = T x * y + x * T y := by
    simp only [hT,hd,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  intro r
  induction r generalizing a with
  | zero => rw [pow_one]; exact hu a ha
  | succ r ih =>
    have h₀ := euler_power m T hm (fun x hx ↦ by rw [hT]; exact he x hx) r (ih a ha)
    have h₁ : T a ∈ m ^ (r+2) := by
      rw [hT,pow_succ']
      exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (hb i) (ih _ (hs i a ha))
    have hx : ((r+1 : ℕ) : ℂ) • a ∈ (m ^ (r+2) : Ideal A) := by
      rw [Algebra.smul_def,map_natCast]
      simpa only [sub_sub_cancel] using (m ^ (r+2) : Ideal A).sub_mem h₁ h₀
    have hn : ((r+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa only [inv_smul_smul₀ hn] using!
      ((m ^ (r+2) : Ideal A).restrictScalars ℂ).smul_mem (((r+1 : ℕ) : ℂ)⁻¹) hx

/-- A common principal neighbourhood of the identity.

Blueprint: harish_chandra.uniform_denominator
-/
theorem identity_neighbourhood {K : Type*} [Group K] (G : ComplexAffineGroup K)
    [Module.Finite ℂ G.Lie] :
    ∃ t : G.Coord, G.point 1 t = 1 ∧ ∀ S : Set G.Coord, (∀ x ∈ S, G.point 1 x = 0) →
      (∀ (Y : G.Lie) x, x ∈ S → Y.val x ∈ S) → ∀ x ∈ S, t*x = 0 := by
  classical
  have := G.finiteType
  have : IsNoetherianRing G.Coord := Algebra.FiniteType.isNoetherianRing ℂ G.Coord
  let e := Module.finBasis ℂ G.Lie
  suffices h : ∃ t : G.Coord, G.point 1 t = 1 ∧ ∀ S : Set G.Coord,
      (∀ x ∈ S, G.point 1 x = 0) → (∀ i x, x ∈ S → (e i).val x ∈ S) →
        ∀ x ∈ S, t*x = 0 by
    obtain ⟨t,ht,h⟩ := h
    exact ⟨t,ht,fun S hu hs ↦ h S hu (fun i ↦ hs (e i))⟩
  refine uniform_denominator (G.point 1) (fun i ↦ (e i).val.toLinearMap) ?_ ?_
  · rw [G.point_one]
    intro x hx ht
    refine identity_cotangent G x hx fun Y ↦ ?_
    let t : Dual ℂ G.Lie :=
      { toFun := fun Z ↦ G.tangent Z x
        map_add' := fun X Y ↦ map_add (Coalgebra.counit (R := ℂ)) (X.val x) (Y.val x)
        map_smul' := fun c X ↦ map_smul (Coalgebra.counit (R := ℂ)) c (X.val x) }
    change t Y = 0
    rw [← e.sum_repr Y,map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul,show t (e i) = 0 from ht i,smul_zero]
  intro i x y
  change (e i).val (x*y) = (e i).val x * y + x * (e i).val y
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,add_comm]

end Langlands.HarishChandra.Orbit
