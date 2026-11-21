import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Homomorphisms from finite-exponent groups to real vector groups

Home entry: `unitary_shimura.original_distinguished_principal_series`.
-/

noncomputable section


namespace Langlands.RealCoveringGroups


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A homomorphism to a real vector group is trivial on a subgroup whose elements
have square one. -/
theorem monoidHom_comp_inclusion_eq_one_of_sq_eq_one
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (Q M : Subgroup G) (hMQ : M ≤ Q)
    (hsquare : ∀ x : M, x ^ 2 = 1) (f : Q →* Multiplicative V) :
    f.comp (M := M) (Subgroup.inclusion (H := M) (K := Q) hMQ) = 1 := by
  apply MonoidHom.ext
  intro x
  let xQ : Q := ⟨(x : G), hMQ x.property⟩
  change (f xQ).toAdd = 0
  have hx : xQ ^ 2 = (1 : Q) := by
    apply Subtype.ext
    exact congrArg (fun t : M ↦ (t : G)) (hsquare x)
  have hpow : (f xQ) ^ 2 = (1 : Multiplicative V) := by
    calc
      (f xQ) ^ 2 = f (xQ ^ 2) := (f.map_pow xQ 2).symm
      _ = f (1 : Q) := congrArg f hx
      _ = 1 := f.map_one
  have htwo : (2 : ℝ) • (f xQ).toAdd = 0 := by
    rw [two_smul]
    simpa only [toAdd_pow, toAdd_one, two_nsmul] using
      congrArg (fun z : Multiplicative V ↦ z.toAdd) hpow
  calc
    (f xQ).toAdd = (1 / 2 : ℝ) • ((2 : ℝ) • (f xQ).toAdd) := by
      rw [smul_smul]
      norm_num
    _ = 0 := by rw [htwo, smul_zero]

end Langlands.RealCoveringGroups
