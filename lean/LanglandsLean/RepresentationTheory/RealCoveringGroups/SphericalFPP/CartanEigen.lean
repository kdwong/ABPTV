import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import Mathlib.Tactic

/-! # The Cartan cyclic subspace in a rank-one operator

Only the compact weights zero and plus or minus two are needed on the cyclic
span of a Cartan vector. No weight restriction is imposed on the full compact
representation. The scalar action on these eigenspaces is the admitted
rank-one result of Section 13. The operator D is half the compact generator.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If D squared acts as minus one on a vector, and T has the same scalar
on the two eigenspaces of D with eigenvalues i and -i, it has that scalar
on the vector. -/
theorem scalar_action_of_square_eq_neg
    (D T : Module.End ℂ V) (c : ℂ)
    (hplus : ∀ x, D x = Complex.I • x → T x = c • x)
    (hminus : ∀ x, D x = -Complex.I • x → T x = c • x)
    (u : V) (hu : D (D u) = -u) : T u = c • u := by
  let p := D u + Complex.I • u
  let m := D u - Complex.I • u
  have hp : D p = Complex.I • p := by
    simp only [p, map_add, map_smul, hu, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul]
    abel
  have hm : D m = -Complex.I • m := by
    simp only [m, map_sub, map_smul, hu, smul_sub, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  have hTp := hplus p hp
  have hTm := hminus m hm
  have hpm : p - m = (2 * Complex.I) • u := by dsimp [p, m]; module
  have he : T (p - m) = c • (p - m) := by
    calc
      T (p - m) = T p - T m := T.map_sub p m
      _ = c • p - c • m := congrArg₂ Sub.sub hTp hTm
      _ = c • (p - m) := (smul_sub c p m).symm
  rw [hpm, map_smul, smul_comm c (2 * Complex.I) u] at he
  have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hh := congrArg (fun x : V ↦ (2 * Complex.I)⁻¹ • x) he
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_smul] using hh

/-- A Cartan vector satisfies D cubed = -D. The admitted scalar actions
on weights zero and plus or minus two therefore determine the operator
on that vector even when other weights occur elsewhere. -/
theorem action_on_cartan_cyclic_subspace
    (D T : Module.End ℂ V) (c : ℂ)
    (hzero : ∀ x, D x = 0 → T x = x)
    (hplus : ∀ x, D x = Complex.I • x → T x = c • x)
    (hminus : ∀ x, D x = -Complex.I • x → T x = c • x)
    (v : V) (hv : D (D (D v)) = -D v) :
    T v = v + (1 - c) • D (D v) := by
  let u := D (D v)
  have hu : D (D u) = -u := by
    have h := congrArg D hv
    simpa only [map_neg, u] using h
  have hTu : T u = c • u := scalar_action_of_square_eq_neg D T c hplus hminus u hu
  have hz : D (v + u) = 0 := by
    change D (v + D (D v)) = 0
    rw [map_add, hv, add_neg_cancel]
  have hTz := hzero (v + u) hz
  calc
    T v = T ((v + u) - u) := by rw [add_sub_cancel_right]
    _ = (v + u) - c • u := by rw [map_sub, hTz, hTu]
    _ = v + (1 - c) • D (D v) := by dsimp [u]; module

/-- The Cartan cubic identity and the three admitted rank-one eigenvalue
formulas give the normalized reflection factor on each Cartan vector.
No global petite condition is assumed. -/
theorem normalizedWeylFactor_eq_on_cartan_cyclic_subspace
    (D T S : Module.End ℂ V) (z : ℂ) (hz : 1 + z ≠ 0)
    (hzero : ∀ x, D x = 0 → T x = x)
    (hplus : ∀ x, D x = Complex.I • x → T x = ((1 - z) / (1 + z)) • x)
    (hminus : ∀ x, D x = -Complex.I • x → T x = ((1 - z) / (1 + z)) • x)
    (v : V) (hv : D (D (D v)) = -D v)
    (hS : S v = v + (2 : ℂ) • D (D v)) :
    T v = normalizedWeylFactor S z v := by
  rw [action_on_cartan_cyclic_subspace D T _ hzero hplus hminus v hv]
  change v + (1 - (1 - z) / (1 + z)) • D (D v) =
    (1 + z)⁻¹ • (v + z • S v)
  rw [hS]
  have hcoeff : 1 - (1 - z) / (1 + z) = (1 + z)⁻¹ * z * 2 := by
    field_simp
    ring
  have hcoeff' : (1 + z)⁻¹ + (1 + z)⁻¹ * z = 1 := by
    field_simp
  rw [hcoeff]
  simp only [smul_add, smul_smul]
  rw [← add_assoc, ← add_smul, hcoeff', one_smul]
  all_goals module

/-- The rank-one operator preserves an embedded Cartan subspace and
restricts to its normalized reflection factor. The quadratic and cubic
identities are precisely the Cartan identities for half a compact root
generator, and impose no condition on the other root strings. -/
theorem rank_one_operator_on_cartan_embedding
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (j : A →ₗ[ℂ] V) (D T : Module.End ℂ V) (S : Module.End ℂ A)
    (z : ℂ) (hz : 1 + z ≠ 0)
    (hzero : ∀ x, D x = 0 → T x = x)
    (hplus : ∀ x, D x = Complex.I • x → T x = ((1 - z) / (1 + z)) • x)
    (hminus : ∀ x, D x = -Complex.I • x → T x = ((1 - z) / (1 + z)) • x)
    (v : A) (hcubic : D (D (D (j v))) = -D (j v))
    (hquadratic : D (D (j v)) = (1 / 2 : ℂ) • (j (S v) - j v)) :
    T (j v) = j (normalizedWeylFactor S z v) := by
  rw [action_on_cartan_cyclic_subspace D T _ hzero hplus hminus (j v) hcubic,
    hquadratic]
  change j v + (1 - (1 - z) / (1 + z)) • ((1 / 2 : ℂ) • (j (S v) - j v)) =
    j ((1 + z)⁻¹ • (v + z • S v))
  rw [map_smul, map_add, map_smul]
  match_scalars <;> field_simp <;> ring

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.normalizedWeylFactor_eq_on_cartan_cyclic_subspace
#print axioms Langlands.RealCoveringGroups.rank_one_operator_on_cartan_embedding
