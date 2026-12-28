import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Coordinates of a finite-dimensional quotient -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {ι V 𝕜 : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- A finite-codimensional stable subspace gives a finite list of coordinate
forms with a common transformation law.

Blueprint: harish_chandra.finite_evaluation_forms
-/
theorem finite_evaluation_forms (L : Submodule 𝕜 V) [Module.Finite 𝕜 (V ⧸ L)]
    (Y : ι → Module.End 𝕜 V) (hy : ∀ i, ∀ v ∈ L, Y i v ∈ L) :
    ∃ (n : ℕ) (q : Fin n → Module.Dual 𝕜 V) (e : ι → Fin n → Fin n → 𝕜),
      (∀ v, (∀ m, q m v = 0) ↔ v ∈ L) ∧ ∀ i m v, q m (Y i v) = ∑ k, e i m k * q k v := by
  have : Module.Finite 𝕜 L.dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  have : Module.Free 𝕜 L.dualAnnihilator :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace 𝕜 L.dualAnnihilator)
  let B := Module.finBasis 𝕜 L.dualAnnihilator
  let T (i : ι) (m) : L.dualAnnihilator :=
    ⟨(B m).val.comp (Y i), (Submodule.mem_dualAnnihilator _).mpr
      fun v hv ↦ (Submodule.mem_dualAnnihilator _).mp (B m).property _ (hy i v hv)⟩
  have hsum (f : L.dualAnnihilator) (v : V) :
      f.val v = ∑ k, B.repr f k * (B k).val v := by
    let l := (Module.Dual.eval 𝕜 V v).comp L.dualAnnihilator.subtype
    have he := congrArg l (B.sum_repr f)
    rw [map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    exact he.symm
  refine ⟨_,fun m ↦ (B m).val,fun i m ↦ B.repr (T i m),fun v ↦ ⟨?_,?_⟩,
    fun i m v ↦ hsum (T i m) v⟩
  · intro hv
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L v).mp fun f hf ↦ ?_
    exact (hsum ⟨f,hf⟩ v).trans (Finset.sum_eq_zero fun i _ ↦ by rw [hv,mul_zero])
  intro hv m
  exact (Submodule.mem_dualAnnihilator _).mp (B m).property v hv

end Langlands.HarishChandra.Casimir
