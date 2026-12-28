import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactOrbitFixedPoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Invariant Hermitian forms for compact matrix representations

The closed convex hull of the orbit of the identity gives the form
for the faithful realization of the Cartan involution in `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

/-- A continuous complex matrix representation of a compact group whose image
is stable under complex conjugation preserves a positive Hermitian form with
real coefficients. The matrix of the form is Hermitian and symmetric. -/
theorem exists_posDef_transpose_eq_invariant_of_compact
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] {n : ℕ}
    (ρ : K →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hρ : Continuous fun k ↦ (ρ k : Matrix (Fin n) (Fin n) ℂ))
    (hconj : ∀ k, ∃ l, (ρ l : Matrix (Fin n) (Fin n) ℂ) =
      (ρ k : Matrix (Fin n) (Fin n) ℂ).map star) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.PosDef ∧ Hᵀ = H ∧
      ∀ k, (ρ k : Matrix (Fin n) (Fin n) ℂ)ᴴ * H * (ρ k : Matrix (Fin n) (Fin n) ℂ) = H := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let r (k : K) : M := ρ k⁻¹
  let T (k : K) : M →ₗ[ℝ] M :=
    (LinearMap.mulRight ℝ (r k)).comp (LinearMap.mulLeft ℝ (r k)ᴴ)
  have hT (k) (A : M) : T k A = (r k)ᴴ * A * r k := rfl
  have hr : Continuous r := hρ.comp continuous_inv
  obtain ⟨H, hH, hfix⟩ := exists_fixed_in_closedConvexHull T
    (fun A ↦ by simp [hT, r]) (fun k l A ↦ by
      have he : r (k * l) = r l * r k := by
        unfold r
        rw [_root_.mul_inv_rev, map_mul]
        rfl
      rw [hT, hT, hT, he, Matrix.conjTranspose_mul]
      simp only [_root_.mul_assoc])
    (fun A ↦ (hr.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hr) 1
  have hS (k : K) : (T k 1).PosDef :=
    (Matrix.PosDef.one : (1 : M).PosDef).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr (ρ k⁻¹).isUnit)
  have hpos : H.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply closedConvexHull_min (t := {A : M | Aᴴ = A}) ?_ ?_
        (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) hH
      · rintro _ ⟨k, rfl⟩
        exact (hS k).isHermitian
      · intro A hA B hB a b _ _ _
        change Aᴴ = A at hA
        change Bᴴ = B at hB
        change (a • A + b • B)ᴴ = a • A + b • B
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          star_trivial, star_trivial, hA, hB]
    intro v hv
    let Q : M →ₗ[ℝ] ℂ := {
      toFun := fun A ↦ star v ⬝ᵥ (A *ᵥ v)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }
    have hQ := Q.continuous_of_finiteDimensional
    have hcont : Continuous fun k ↦ (Q (T k 1)).re :=
      Complex.continuous_re.comp (hQ.comp ((hr.matrix_conjTranspose.matrix_mul
        (continuous_const (y := (1 : M)))).matrix_mul hr))
    obtain ⟨k, _, hk⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hp (g) : 0 < Q (T g 1) := (hS g).dotProduct_mulVec_pos hv
    change 0 < Q H
    apply (hp k).trans_le
    apply closedConvexHull_min (t := {A : M | Q (T k 1) ≤ Q A}) ?_
      (convex_halfSpace_ge Q.isLinear _) (isClosed_le continuous_const hQ) hH
    rintro _ ⟨g, rfl⟩
    exact Complex.le_def.mpr ⟨hk (Set.mem_univ g),
      (Complex.lt_def.mp (hp k)).2.symm.trans (Complex.lt_def.mp (hp g)).2⟩
  have hinv (k : K) : (ρ k : M)ᴴ * H * (ρ k : M) = H := by
    simpa only [hT, r, inv_inv] using hfix k⁻¹
  refine ⟨H + Hᵀ, hpos.add hpos.transpose, ?_, fun k ↦ ?_⟩
  · rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have ht : (ρ k : M)ᴴ * Hᵀ * (ρ k : M) = Hᵀ := by
    obtain ⟨l, hl⟩ := hconj k
    have h₁ : (ρ l : M)ᵀ = (ρ k : M)ᴴ := by
      rw [hl]
      rfl
    have h₂ : ((ρ l : M)ᴴ)ᵀ = (ρ k : M) := by
      rw [hl]
      ext i j
      simp
    have h := congrArg Matrix.transpose (hinv l)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h₁, h₂, ← Matrix.mul_assoc] at h
    exact h
  rw [Matrix.mul_add, Matrix.add_mul, hinv, ht]

end Langlands.RealCoveringGroups
