import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerPolarization
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.TensorPower.Pairing

/-!
# The symmetric-power pairing

The permutation average gives the pairing with the dual symmetric power. Diagonal powers of a real dual subspace suffice to separate the symmetric tensors.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- The averaged tensor pairing descends to symmetric powers and separates
the symmetric power of the original space.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_symmetricPower_dual_pairing [Module.Finite ℂ V] (n : ℕ) :
    ∃ P : Sym[ℂ]^n (Module.Dual ℂ V) →ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n V),
      (∀ (f : Fin n → Module.Dual ℂ V) (x : Fin n → V),
        P (SymmetricPower.tprod ℂ f) (SymmetricPower.tprod ℂ x) =
          (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, f i (x (e i))) ∧
      ∀ s, (∀ f, P f s = 0) → s = 0 := by
  classical
  let T := ⨂[ℂ]^n V
  let T' := ⨂[ℂ]^n (Module.Dual ℂ V)
  let S := Sym[ℂ]^n V
  let π : T →ₗ[ℂ] S := SymmetricPower.mk ℂ (Fin n) V
  let tp : MultilinearMap ℂ (fun _ : Fin n ↦ V) T := PiTensorProduct.tprod ℂ
  let c : ℂ := (n.factorial : ℂ)⁻¹
  let avg : MultilinearMap ℂ (fun _ : Fin n ↦ V) T :=
    c • ∑ e : Equiv.Perm (Fin n), tp.domDomCongr e
  have havg (x : Fin n → V) : avg x = c • ∑ e : Equiv.Perm (Fin n), tp (x ∘ e) := by
    simp only [avg, smul_apply, sum_apply, MultilinearMap.domDomCongr_apply, Function.comp_def]
  have hsym (e : Equiv.Perm (Fin n)) (x : Fin n → V) : avg (x ∘ e) = avg x := by
    rw [havg, havg]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ (fun _ ↦ rfl)
  obtain ⟨j, hj, _⟩ := existsUnique_symmetricPower_lift avg hsym
  have hπj : π.comp j = LinearMap.id := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro x
    rw [LinearMap.comp_apply, LinearMap.id_apply, hj, havg, map_smul, map_sum]
    change c • (∑ e : Equiv.Perm (Fin n), SymmetricPower.tprod ℂ (x ∘ e)) = _
    have hs : (∑ e : Equiv.Perm (Fin n), SymmetricPower.tprod ℂ (x ∘ e)) =
        ∑ _ : Equiv.Perm (Fin n), SymmetricPower.tprod ℂ x :=
      Finset.sum_congr rfl (fun e _ ↦ SymmetricPower.tprod_equiv e x)
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    change ((n.factorial : ℂ)⁻¹ * (n.factorial : ℂ)) • _ = _
    rw [inv_mul_cancel₀, one_smul]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let D : MultilinearMap ℂ (fun _ : Fin n ↦ Module.Dual ℂ V) (Module.Dual ℂ S) :=
    (LinearMap.lcomp ℂ ℂ j).compMultilinearMap (TensorPower.multilinearMapToDual ℂ V n)
  have hD (f : Fin n → Module.Dual ℂ V) (x : Fin n → V) :
      D f (SymmetricPower.tprod ℂ x) = c * ∑ e : Equiv.Perm (Fin n), ∏ i, f i (x (e i)) := by
    change TensorPower.multilinearMapToDual ℂ V n f (j (SymmetricPower.tprod ℂ x)) = _
    rw [hj, havg, map_smul, map_sum, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    exact TensorPower.multilinearMapToDual_apply_tprod f (x ∘ e)
  have hDsym (e : Equiv.Perm (Fin n)) (f : Fin n → Module.Dual ℂ V) : D (f ∘ e) = D f := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro x
    rw [hD, hD]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight e⁻¹)
    intro a
    apply Fintype.prod_equiv e
    intro i
    change f (e i) (x (a i)) = f (e i) (x ((a * e⁻¹) (e i)))
    rw [Equiv.Perm.mul_apply]
    exact congrArg (fun j ↦ f (e i) (x (a j))) (e.symm_apply_apply i).symm
  obtain ⟨P, hP, _⟩ := existsUnique_symmetricPower_lift D hDsym
  refine ⟨P, ?_, ?_⟩
  · intro f x
    rw [hP, hD]
  · intro s hs
    let L : T' →ₗ[ℂ] ℂ := (LinearMap.applyₗ (j s)).comp PiTensorProduct.dualDistrib
    have hL : L = 0 := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      have h := hs (SymmetricPower.tprod ℂ f)
      rw [hP] at h
      change TensorPower.multilinearMapToDual ℂ V n f (j s) = 0 at h
      change PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f) (j s) = 0
      have he : PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f) =
          TensorPower.multilinearMapToDual ℂ V n f := by
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro x
        change PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f) (PiTensorProduct.tprod ℂ x) =
          TensorPower.multilinearMapToDual ℂ V n f (PiTensorProduct.tprod ℂ x)
        rw [PiTensorProduct.dualDistrib_apply, TensorPower.multilinearMapToDual_apply_tprod]
      exact DFunLike.congr_fun he (j s) |>.trans h
    have hdual (f : Module.Dual ℂ T) : f (j s) = 0 := by
      let e : T' ≃ₗ[ℂ] Module.Dual ℂ T := PiTensorProduct.dualDistribEquiv
      obtain ⟨y, rfl⟩ := e.surjective f
      change L y = 0
      rw [hL, LinearMap.zero_apply]
    let b := Module.Free.chooseBasis ℂ T
    have hj0 : j s = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext i
      exact hdual (b.coord i)
    have he := DFunLike.congr_fun hπj s
    change π (j s) = s at he
    rw [hj0, map_zero] at he
    exact he.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Diagonal evaluations on an integer submodule of the dual containing a
complex basis separate the homogeneous symmetric tensors.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_symmetricPower_diagonal_evaluation [Module.Finite ℂ V] (n : ℕ) :
    ∃ A : Module.Dual ℂ V → Module.Dual ℂ (Sym[ℂ]^n V),
      (∀ (f : Module.Dual ℂ V) (x : Fin n → V),
        A f (SymmetricPower.tprod ℂ x) = ∏ i, f (x i)) ∧
      ∀ {J : Type} [Fintype J] (L : Submodule ℤ (Module.Dual ℂ V))
        (b : Module.Basis J ℂ (Module.Dual ℂ V)),
        (∀ j, b j ∈ L) → ∀ s, (∀ f ∈ L, A f s = 0) → s = 0 := by
  classical
  obtain ⟨P, hP, hsep⟩ := exists_symmetricPower_dual_pairing (V := V) n
  let A (f : Module.Dual ℂ V) := P (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ f))
  refine ⟨A, ?_, ?_⟩
  · intro f x
    change P (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ f)) (SymmetricPower.tprod ℂ x) = _
    rw [hP]
    have he (e : Equiv.Perm (Fin n)) : (∏ i, f (x (e i))) = ∏ i, f (x i) :=
      Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    have hsum : (∑ e : Equiv.Perm (Fin n), ∏ i, f (x (e i))) =
        ∑ _ : Equiv.Perm (Fin n), ∏ i, f (x i) := Finset.sum_congr rfl (fun e _ ↦ he e)
    change (n.factorial : ℂ)⁻¹ * (∑ e : Equiv.Perm (Fin n), ∏ i, f (x (e i))) = _
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  · intro J _ L b hb s hs
    let F : Sym[ℂ]^n (Module.Dual ℂ V) →ₗ[ℂ] ℂ := (LinearMap.applyₗ s).comp P
    have hker : Submodule.span ℂ {x | ∃ f ∈ L,
        x = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ f)} ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, hf, rfl⟩
      exact hs f hf
    rw [span_symmetricPower_diagonal_of_integer_submodule L b hb n] at hker
    exact hsep s fun f ↦ hker (Submodule.mem_top (x := f))

/-- Diagonal evaluation is contravariant under the linear map on the dual.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem symmetricPower_diagonal_evaluation_comp
    {n : ℕ} (A : Module.Dual ℂ V → Module.Dual ℂ (Sym[ℂ]^n V))
    (hA : ∀ (f : Module.Dual ℂ V) (x : Fin n → V), A f (SymmetricPower.tprod ℂ x) = ∏ i, f (x i))
    (r : V →ₗ[ℂ] V) (R : Sym[ℂ]^n V →ₗ[ℂ] Sym[ℂ]^n V)
    (hR : ∀ x : Fin n → V, R (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (r ∘ x))
    (f : Module.Dual ℂ V) (s : Sym[ℂ]^n V) :
    A f (R s) = A (f.comp r) s := by
  have he : (A f).comp R = A (f.comp r) := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro x
    rw [LinearMap.comp_apply, hR, hA, hA]
    rfl
  exact DFunLike.congr_fun he s

end Langlands.RealCoveringGroups
