import LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.EnvelopingSymmetrization
import Mathlib.LinearAlgebra.Trace

/-!
# Trace forms on homogeneous symmetric powers

The trace of an enveloping action after symmetrization is an invariant
homogeneous form. Its restriction to a simultaneous weight basis is the
sum of the powers of the weights.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open Module LieAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

/-- The trace form obtained from symmetrization is infinitesimally
invariant and evaluates on powers by taking the trace of a power. -/
theorem exists_symmetricPower_trace_form (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ) :
    ∃ φ : Sym[ℂ]^n g →ₗ[ℂ] ℂ,
      (∀ X : g, φ (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)) =
        LinearMap.trace ℂ V ((r X) ^ n)) ∧
      ∀ (X : g) (D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g),
        (∀ v : Fin n → g, D (SymmetricPower.tprod ℂ v) =
          ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆)) →
        ∀ a, φ (D a) = 0 := by
  classical
  let U := UniversalEnvelopingAlgebra ℂ g
  let ιg : g →ₗ⁅ℂ⁆ U := UniversalEnvelopingAlgebra.ι ℂ
  let E := UniversalEnvelopingAlgebra.lift ℂ r
  obtain ⟨S, hS, _, _⟩ := exists_enveloping_symmetrization (g := g) n
  let φ := (LinearMap.trace ℂ V).comp (E.toLinearMap.comp S)
  refine ⟨φ, ?_, ?_⟩
  · intro X
    have hS' : S (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)) = (ιg X) ^ n := by
      rw [hS]
      simp only [Function.comp_def, List.ofFn_const, List.map_replicate, List.prod_replicate,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    change LinearMap.trace ℂ V (E (S (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)))) = _
    rw [hS', map_pow]
    exact congrArg (fun Y : Module.End ℂ V ↦ LinearMap.trace ℂ V (Y ^ n))
      (UniversalEnvelopingAlgebra.lift_ι_apply ℂ r X)
  · intro X D hD a
    have he := LinearMap.congr_fun (enveloping_symmetrization_comp_ad n X S D hS hD) a
    change ⁅ιg X, S a⁆ = S (D a) at he
    change LinearMap.trace ℂ V (E (S (D a))) = 0
    rw [← he, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
      ← LieRing.of_associative_ring_bracket]
    exact LinearMap.trace_lie _ _

/-- In a simultaneous weight basis, the trace of a power is the sum of
the corresponding powers of the weights. -/
theorem trace_pow_eq_sum_of_basis_eigenvectors
    {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I ℂ V) (L : Module.End ℂ V) (weight : I → ℂ)
    (hweight : ∀ i, L (b i) = weight i • b i) (n : ℕ) :
    LinearMap.trace ℂ V (L ^ n) = ∑ i, (weight i) ^ n := by
  have hp (i : I) : ∀ m : ℕ, (L ^ m) (b i) = (weight i) ^ m • b i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hweight, smul_smul, pow_succ]
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  apply Finset.sum_congr rfl
  intro i _
  change LinearMap.toMatrix b b (L ^ n) i i = weight i ^ n
  rw [LinearMap.toMatrix_apply, hp, map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same]
  simp

end Langlands.RealCoveringGroups
