import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Analysis.Complex.Basic

/-! # Nilpotent exponentials on direct sums and tensor products -/

noncomputable section

open Module TensorProduct IsNilpotent

namespace Langlands.HarishChandra

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Module ℚ M] [Module ℚ N] {D : End ℂ M} {E : End ℂ N}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Direct sums of nilpotents and their exponentials.

Blueprint: harish_chandra.nilpotent_exp
-/
theorem nilpotent_exp_sum (hd : IsNilpotent D) (he : IsNilpotent E) :
    IsNilpotent (D.prodMap E) ∧ exp (D.prodMap E) = (exp D).prodMap (exp E) := by
  have hp : IsNilpotent (D,E) := by
    obtain ⟨a,ha⟩ := hd
    obtain ⟨b,hb⟩ := he
    refine ⟨max a b,?_⟩
    rw [Prod.pow_mk,pow_eq_zero_of_le (le_max_left a b) ha,pow_eq_zero_of_le (le_max_right a b) hb]
    rfl
  let p := LinearMap.prodMapAlgHom ℂ M N
  have h : exp (D,E) = (exp D,exp E) :=
    Prod.ext (hp.map_exp (RingHom.fst _ _)) (hp.map_exp (RingHom.snd _ _))
  refine ⟨hp.map p,?_⟩
  change exp (p (D,E)) = p (exp D,exp E)
  rw [← hp.map_exp,h]

/-- The diagonal action on a tensor product exponentiates on each factor.

Blueprint: harish_chandra.nilpotent_exp
-/
theorem nilpotent_exp_tensor (hd : IsNilpotent D) (he : IsNilpotent E) :
    IsNilpotent (D.rTensor N + E.lTensor M) ∧
    ∀ x y, exp (D.rTensor N + E.lTensor M) (x ⊗ₜ[ℂ] y) = exp D x ⊗ₜ[ℂ] exp E y := by
  have hD : IsNilpotent (D.rTensor N) := hd.map (End.rTensorAlgHom ℂ M N)
  have hE : IsNilpotent (E.lTensor M) := he.map (End.lTensorAlgHom ℂ N M)
  have h : Commute (D.rTensor N) (E.lTensor M) := by
    ext
    simp
  have h₁ : exp (D.rTensor N) = (exp D).rTensor N := (hd.map_exp (End.rTensorAlgHom ℂ M N)).symm
  have h₂ : exp (E.lTensor M) = (exp E).lTensor M := (he.map_exp (End.lTensorAlgHom ℂ N M)).symm
  refine ⟨h.isNilpotent_add hD hE,fun x y ↦ ?_⟩
  rw [exp_add_of_commute h hD hE,h₁,h₂,End.mul_apply,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]

omit [Module ℚ N] in
/-- An infinitesimally fixed image is fixed under the exponential.

Blueprint: harish_chandra.nilpotent_exp
-/
theorem nilpotent_exp_fixed (hd : IsNilpotent D) (f : M →ₗ[ℂ] N)
    (hf : ∀ v, f (D v) = E (f v)) (v : M) (hv : E (f v) = 0) : f (exp D v) = f v := by
  let _ : Module ℚ N := Module.compHom N (algebraMap ℚ ℂ)
  have hz (n : ℕ) : f ((D^(n+1)) v) = 0 := by
    induction n with
    | zero => rw [zero_add,pow_one,hf,hv]
    | succ n hn => rw [pow_succ',End.mul_apply,hf,hn,map_zero]
  obtain ⟨k,hk⟩ := hd
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk),Finset.sum_range_succ']
  simp [LinearMap.sum_apply,map_rat_smul,hz]

end Langlands.HarishChandra
