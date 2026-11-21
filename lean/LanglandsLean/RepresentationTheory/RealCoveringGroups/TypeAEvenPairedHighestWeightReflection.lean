import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAIsotropicPlaneReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalReflectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation

/-! # Reflection of the final coordinate of an even paired highest weight -/

noncomputable section

open Matrix Module LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "L[" op "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op)

set_option maxHeartbeats 1000000 in
/-- The monomial conjugation of the paired root matrices expressed in
the standard skew matrix algebra. -/
theorem typeAIsotropicReflection_conjugate_rootVector
    {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ)
    (F : so (κ ⊕ κ) ℂ ≃ₗ⁅ℂ⁆ L[orthogonalEvenOpposite (ι := κ)])
    (hF : ∀ A : so (κ ⊕ κ) ℂ, (A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * (F A : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ)) :
    let J := κ ⊕ κ
    let op := orthogonalEvenOpposite (ι := κ)
    let ho := orthogonalEvenOpposite_involutive (ι := κ)
    let s : J ≃ J := Equiv.swap (.inl a) (.inr a)
    let c : J → ℂ := Sum.elim (fun i ↦ if i = a then 2 else 1)
      (fun i ↦ if i = a then (2 : ℂ)⁻¹ else 1)
    let R := Matrix.diagonal (fun j : J ↦ if j = .inr a then (-1 : ℂ) else 1)
    ∀ i j, R * (F.symm (orthogonalPairingRootVector op ho i j) : Matrix J J ℂ) * R =
      (c i * c (s j)) • (F.symm (orthogonalPairingRootVector op ho (s i) (s j)) : Matrix J J ℂ) := by
  intro J op ho s c R i j
  let P := orthogonalIsotropicChange (ι := κ)
  let D := orthogonalPairingMonomialMatrix s c
  let Q (i j : J) := orthogonalPairingRootVector op ho i j
  let B (i j : J) : Matrix J J ℂ := F.symm (Q i j)
  have hR : R * P = P * D := typeAOrthogonalIsotropicChange_reflection a
  have hB (i j : J) : B i j * P = P * (Q i j : Matrix J J ℂ) := by
    have h := hF (F.symm (Q i j))
    rw [F.apply_symm_apply] at h
    exact h
  have hsL : s (.inl a) = .inr a := Equiv.swap_apply_left _ _
  have hsR : s (.inr a) = .inl a := Equiv.swap_apply_right _ _
  have hsL' (x : κ) (hx : x ≠ a) : s (.inl x) = .inl x :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (Sum.inl.inj h)) Sum.inl_ne_inr
  have hsR' (x : κ) (hx : x ≠ a) : s (.inr x) = .inr x :=
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h ↦ hx (Sum.inr.inj h))
  have hso (x : J) : s (op x) = op (s x) := by
    rcases x with x | x
    · change s (.inr x) = op (s (.inl x))
      by_cases hx : x = a
      · subst x
        simp only [hsL, hsR, op, orthogonalEvenOpposite]
      · simp only [hsL' x hx, hsR' x hx, op, orthogonalEvenOpposite]
    · change s (.inl x) = op (s (.inr x))
      by_cases hx : x = a
      · subst x
        simp only [hsL, hsR, op, orthogonalEvenOpposite]
      · simp only [hsL' x hx, hsR' x hx, op, orthogonalEvenOpposite]
  have hco (x : J) : c (op x) = c (s x) := by
    rcases x with x | x
    · change c (.inr x) = c (s (.inl x))
      by_cases hx : x = a
      · subst x
        rw [hsL]
      · simp [hsL' x hx, c, hx]
    · change c (.inl x) = c (s (.inr x))
      by_cases hx : x = a
      · subst x
        rw [hsR]
      · simp [hsR' x hx, c, hx]
  have hD : D * (Q i j : Matrix J J ℂ) * D =
      (c i * c (s j)) • (Q (s i) (s j) : Matrix J J ℂ) :=
    orthogonalPairingMonomialMatrix_sandwich_rootVector op ho s
      (Equiv.swap_apply_self _ _) hso c hco i j
  change R * B i j * R = (c i * c (s j)) • B (s i) (s j)
  apply orthogonalIsotropicChange_mul_right_cancel
  change (R * B i j * R) * P = ((c i * c (s j)) • B (s i) (s j)) * P
  calc
    (R * B i j * R) * P = R * B i j * (R * P) := by rw [mul_assoc]
    _ = R * (B i j * P) * D := by rw [hR]; simp only [mul_assoc]
    _ = (R * P) * Q i j * D := by rw [hB]; simp only [mul_assoc]
    _ = P * (D * Q i j * D) := by rw [hR]; simp only [mul_assoc]
    _ = ((c i * c (s j)) • B (s i) (s j)) * P := by
      rw [hD, mul_smul_comm, smul_mul_assoc, hB]

local notation "T[" r "]" => (Fin (r + 1) ⊕ Fin (r + 1))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "S[" J "]" => LieSubalgebra.toSubmodule (so J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥S[J])
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "ιₛ[" U "]" => ((GeneralLinearGroup.det.comp (K[U]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Reflection in the final coordinate plane preserves the highest-vector
relations and negates precisely the last paired diagonal weight.

Blueprint: unitary_shimura.type_a_even_paired_highest_weight_reflection
-/
theorem typeAEvenPairedHighestWeight_reflection
    (r : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K[T[r]] V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
    (hφ : ∀ (z : ℂ) (X : 𝔨[T[r]]) (a b : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) a b =
      z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) a b : ℝ))
    (F : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[orthogonalEvenOpposite (ι := Fin (r + 1))])
    (hF : ∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ))
    (m : Fin (r + 1) → ℤ) (v : V) (hv : v ≠ 0) :
    let h : T[r] → ℝ := Sum.elim (fun i ↦ -((r + 1 : ℕ) - (i.val : ℝ)))
      (fun i ↦ (r + 1 : ℕ) - (i.val : ℝ))
    let d := (complexifiedFiniteRepresentationLieHom hV (ρ.comp ιₛ[T[r]]) hρ).comp
      (φ.trans F).symm.toLieHom
    let Q := orthogonalPairingRootVector (orthogonalEvenOpposite (ι := Fin (r + 1)))
      orthogonalEvenOpposite_involutive
    let a := Fin.last r
    let g := typeAOrthogonalReflection (.inr a : T[r])
    (∀ i, d (Q (.inr i) (.inr i)) v = (m i : ℂ) • v) →
    (∀ i j, h j < h i → d (Q i j) v = 0) →
    ρ g v ≠ 0 ∧
      (∀ i, d (Q (.inr i) (.inr i)) (ρ g v) =
        ((if i = a then -m i else m i : ℤ) : ℂ) • ρ g v) ∧
      (∀ i j, h j < h i → d (Q i j) (ρ g v) = 0) := by
  intro h d Q a g hw hp
  let s : T[r] ≃ T[r] := Equiv.swap (.inl a) (.inr a)
  let c : T[r] → ℂ := Sum.elim (fun i ↦ if i = a then 2 else 1)
    (fun i ↦ if i = a then (2 : ℂ)⁻¹ else 1)
  have hginv : g⁻¹ = g := Subtype.ext (Units.ext rfl)
  have hgg (w : V) : ρ g (ρ g w) = w := by
    have hg : g * g = 1 := by simpa only [hginv] using inv_mul_cancel g
    rw [← Module.End.mul_apply, ← map_mul, hg, map_one]
    rfl
  have htw (i j : T[r]) : d (Q i j) (ρ g v) =
      (c i * c (s j)) • ρ g (d (Q (s i) (s j)) v) := by
    let X := (φ.trans F).symm (Q i j)
    let Y := (φ.trans F).symm ((c i * c (s j)) • Q (s i) (s j))
    let R := Matrix.diagonal (fun j : T[r] ↦ if j = .inr a then (-1 : ℂ) else 1)
    have hY : (φ Y : Matrix T[r] T[r] ℂ) = R * (φ X : Matrix T[r] T[r] ℂ) * R := by
      change (φ (φ.symm (F.symm ((c i * c (s j)) • Q (s i) (s j)))) : Matrix T[r] T[r] ℂ) =
        R * (φ (φ.symm (F.symm (Q i j))) : Matrix T[r] T[r] ℂ) * R
      rw [φ.apply_symm_apply, φ.apply_symm_apply, map_smul]
      exact (typeAIsotropicReflection_conjugate_rootVector a F hF i j).symm
    have hrel := typeAOrthogonalReflection_complexDifferential hV ρ hρ φ hφ
      (.inr a) X Y hY (ρ g v)
    change d ((c i * c (s j)) • Q (s i) (s j)) (ρ g (ρ g v)) =
      ρ g (d (Q i j) (ρ g v)) at hrel
    rw [hgg] at hrel
    have he := congrArg (fun w ↦ ρ g w) hrel
    rw [hgg] at he
    rw [map_smul, LinearMap.smul_apply, map_smul] at he
    exact he.symm
  refine ⟨fun hz ↦ hv (by simpa only [hgg, map_zero] using congrArg (fun w ↦ ρ g w) hz),
    ?_, ?_⟩
  · intro i
    rw [htw]
    by_cases hi : i = a
    · subst i
      have hs : s (.inr a) = .inl a := Equiv.swap_apply_right _ _
      have hneg : Q (.inl a) (.inl a) = -Q (.inr a) (.inr a) :=
        orthogonalPairingRootVector_opp_eq_neg orthogonalEvenOpposite
          orthogonalEvenOpposite_involutive (Sum.inr a) (Sum.inr a)
      rw [hs, hneg, map_neg, LinearMap.neg_apply, hw, map_neg, map_smul]
      norm_num [c, neg_smul]
    · have hs : s (.inr i) = .inr i :=
        Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun he ↦ hi (Sum.inr.inj he))
      rw [hs, hw, map_smul]
      simp [c, hi]
  · intro i j hij
    rcases typeALastPlaneSwap_positive_or_zero r i j hij with hp' | hz
    · rw [htw, hp _ _ hp', map_zero, smul_zero]
    · have hQ : Q i j = 0 := Subtype.ext hz
      rw [hQ, map_zero, LinearMap.zero_apply]

end Langlands.RealCoveringGroups
