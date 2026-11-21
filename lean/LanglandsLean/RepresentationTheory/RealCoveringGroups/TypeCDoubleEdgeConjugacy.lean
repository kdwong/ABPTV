import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticShortRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction

/-! # Compact symplectic rotations at a double edge -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace Langlands.RealCoveringGroups

private abbrev M₄ := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

local notation "R" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "KC" => symplecticOrthogonalSubgroup ι

private theorem symplecticBlockInclusion_mem_orthogonal (e : Fin 2 ⊕ β ≃ ι)
    (g : symplecticGroup (Fin 2) ℝ) (hg : (g : M₄) ∈ orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ) :
    symplecticBlockInclusion e g ∈ KC := by
  change (symplecticBlockInclusion e g : R) ∈ orthogonalGroup (ι ⊕ ι) ℝ
  let f := reindexAlgEquiv ℝ ℝ (symplecticBlockIndex e)
  let B := fromBlocks (g : M₄) 0 0 (1 : Matrix (β ⊕ β) (β ⊕ β) ℝ)
  have ht : (f B)ᵀ = f Bᵀ := rfl
  rw [mem_orthogonalGroup_iff'] at hg ⊢
  change (f B)ᵀ * f B = 1
  rw [ht, ← map_mul, ← f.map_one]
  apply congrArg f
  change (fromBlocks (g : M₄) 0 0 (1 : Matrix (β ⊕ β) (β ⊕ β) ℝ))ᵀ * B = 1
  simp [B, fromBlocks_transpose, fromBlocks_multiply, hg]

private def coordinatePhase (e : Fin 2 ⊕ β ≃ ι) (k : Fin 2) (t : ℝ) :
    symplecticGroup ι ℝ :=
  symplecticBlockInclusion e (symplecticCoordinateRotations
    (Multiplicative.ofAdd (Pi.single k t)))

private theorem coordinatePhase_eq (e : Fin 2 ⊕ β ≃ ι) (k : Fin 2) (t : ℝ) :
    coordinatePhase e k t =
      symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single (e (.inl k)) t)) := by
  rw [coordinatePhase, symplecticBlockInclusion_coordinateRotations]
  congr 2
  funext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rcases x with x | x
  · simp [Function.comp_apply, Pi.single_apply, e.injective.eq_iff]
  · simp [Function.comp_apply, e.injective.eq_iff]

private theorem pairPhase_zero (t : ℝ) : (Pi.single 0 t : Fin 2 → ℝ) = ![t, 0] := by
  funext k
  fin_cases k <;> simp

private theorem pairPhase_one (t : ℝ) : (Pi.single 1 t : Fin 2 → ℝ) = ![0, t] := by
  funext k
  fin_cases k <;> simp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two long curves on a compact symplectic coordinate pair are
interchanged by the short quarter-turn. Their opposite-angle product
is conjugate to the short curve in the compact group.

Blueprint: unitary_shimura.type_c_double_edge_rotations
-/
theorem typeC_compactDoubleEdge_curve_conjugacies (e : Fin 2 ⊕ β ≃ ι)
    (α β₀ β₁ : ℝ → KC)
    (hα : ∀ t, (α t).val = symplecticBlockInclusion e (symplecticPlaneRotation t))
    (hβ₀ : ∀ t, (β₀ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single (e (.inl 0)) t)))
    (hβ₁ : ∀ t, (β₁ t).val = symplecticCoordinateRotations
      (Multiplicative.ofAdd (Pi.single (e (.inl 1)) t))) :
    (∀ t, β₁ t = α (Real.pi / 2) * β₀ t * (α (Real.pi / 2))⁻¹) ∧
      ∃ u : KC, ∀ t, β₀ t * β₁ (-t) = u * α t * u⁻¹ := by
  let f : symplecticGroup (Fin 2) ℝ →* symplecticGroup ι ℝ := symplecticBlockInclusion e
  let P (t : ℝ) : symplecticGroup (Fin 2) ℝ :=
    symplecticCoordinateRotations (Multiplicative.ofAdd (![t, 0] : Fin 2 → ℝ))
  let Q (t : ℝ) : symplecticGroup (Fin 2) ℝ :=
    symplecticCoordinateRotations (Multiplicative.ofAdd (![0, t] : Fin 2 → ℝ))
  let S := symplecticPlaneRotation
  have h₀ (t : ℝ) : (β₀ t).val = f (P t) := by
    exact (hβ₀ t).trans ((coordinatePhase_eq e 0 t).symm.trans (by
      change f (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single 0 t))) = f (P t)
      rw [pairPhase_zero]))
  have h₁ (t : ℝ) : (β₁ t).val = f (Q t) := by
    exact (hβ₁ t).trans ((coordinatePhase_eq e 1 t).symm.trans (by
      change f (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single 1 t))) = f (Q t)
      rw [pairPhase_one]))
  constructor
  · intro t
    have hsmall : Q t * S (Real.pi / 2) = S (Real.pi / 2) * P t :=
      (symplecticPlaneRotation_quarter_interchanges_coordinateRotations t).symm
    have hlarge : f (Q t) * f (S (Real.pi / 2)) = f (S (Real.pi / 2)) * f (P t) :=
      ((f.map_mul _ _).symm.trans (congrArg f hsmall)).trans (f.map_mul _ _)
    have h : β₁ t * α (Real.pi / 2) = α (Real.pi / 2) * β₀ t := by
      apply Subtype.ext
      change (β₁ t).val * (α (Real.pi / 2)).val = (α (Real.pi / 2)).val * (β₀ t).val
      rw [h₁ t, hα (Real.pi / 2), h₀ t]
      exact hlarge
    exact eq_mul_inv_of_mul_eq h
  let w := P (Real.pi / 2) * S (Real.pi / 4)
  have hw : f w ∈ KC := by
    have hp : f (P (Real.pi / 2)) ∈ KC := by
      change symplecticBlockInclusion e (symplecticCoordinateRotations
        (Multiplicative.ofAdd (![Real.pi / 2, 0] : Fin 2 → ℝ))) ∈ KC
      rw [symplecticBlockInclusion_coordinateRotations]
      exact symplecticCoordinateRotations_mem_orthogonal _
    have hs : f (S (Real.pi / 4)) ∈ KC :=
      symplecticBlockInclusion_mem_orthogonal e _ (symplecticPlaneRotation_mem_orthogonalGroup _)
    change f (P (Real.pi / 2) * S (Real.pi / 4)) ∈ KC
    rw [f.map_mul]
    exact (KC).mul_mem hp hs
  obtain ⟨k, hk⟩ : ∃ k : KC, k.val = f w := ⟨⟨f w, hw⟩, rfl⟩
  refine ⟨k⁻¹, fun t ↦ ?_⟩
  have hangle : (![t, 0] : Fin 2 → ℝ) + ![0, -t] = ![t, -t] := by
    funext i
    fin_cases i <;> simp
  have hprod : P t * Q (-t) =
      symplecticCoordinateRotations (Multiplicative.ofAdd (![t, -t] : Fin 2 → ℝ)) := by
    dsimp only [P, Q]
    rw [← map_mul symplecticCoordinateRotations]
    exact congrArg (fun a : Fin 2 → ℝ ↦ symplecticCoordinateRotations (Multiplicative.ofAdd a)) hangle
  have hsmall : w * (P t * Q (-t)) = S t * w := by
    rw [hprod]
    exact symplecticPlaneRotation_opposite_coordinateRotations t
  have hlarge : f w * (f (P t) * f (Q (-t))) = f (S t) * f w :=
    ((congrArg (fun a ↦ f w * a) (f.map_mul _ _).symm).trans
      ((f.map_mul _ _).symm.trans (congrArg f hsmall))).trans (f.map_mul _ _)
  have h : k * (β₀ t * β₁ (-t)) = α t * k := by
    apply Subtype.ext
    change k.val * ((β₀ t).val * (β₁ (-t)).val) = (α t).val * k.val
    rw [hk, h₀ t, h₁ (-t), hα t]
    exact hlarge
  rw [inv_inv]
  exact (eq_inv_mul_of_mul_eq h).trans (mul_assoc k⁻¹ (α t) k).symm

end Langlands.RealCoveringGroups
