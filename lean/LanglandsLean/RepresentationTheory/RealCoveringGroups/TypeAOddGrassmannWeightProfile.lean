import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannFirstOccurrence

/-! # Matching highest weights in odd orthogonal Grassmannians -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "ιₛ[" U "]" => ((GeneralLinearGroup.det.comp (K[U]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "op[" r "]" => (orthogonalOddOpposite (ι := Fin r))
local notation "ho[" r "]" => (orthogonalOddOpposite_involutive (ι := Fin r))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "Planes[" r "]" => (Fin r → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A
local notation "C[" A "]" => coind (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)

local instance oddGrassmannProfileRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Two odd orthogonal Grassmannian types with the same paired
highest weight are equivalent.

Blueprint: unitary_shimura.type_a_odd_grassmann_matching_weights
-/
theorem exists_typeAOddGrassmannOrthogonalEquiv_of_matching_weights
    (r : ℕ) (A A' : Finset T[r]) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T[r]] V) [IsIrreducible ρ]
    (σ : Representation ℂ K[T[r]] W) [IsIrreducible σ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (hσ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW (σ.comp ιₛ[T[r]]))
    (f : ρ.IntertwiningMap C[A]) (f' : σ.IntertwiningMap C[A']) (hf : f ≠ 0) (hf' : f' ≠ 0)
    (e e' : Planes[r]) (E E' : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r])
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0) (m : Fin r → ℤ) :
    let h : T[r] → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight r)
    let Q := orthogonalPairingRootVector op[r] ho[r]
    let Z (t : Planes[r]) (i : Fin r) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
      (typeACompactPlaneRotation (t i)) (typeACompactPlaneRotation_zero (t i))
    let d := (complexifiedFiniteRepresentationLieHom hV _ hρ).comp E.symm.toLieHom
    let d' := (complexifiedFiniteRepresentationLieHom hW _ hσ).comp E'.symm.toLieHom
    (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
      E (Z e i) = Q (.inr (.inr i)) (.inr (.inr i))) →
    (∀ i, e' i (.inl 0) = .inr (.inl i) ∧ e' i (.inl 1) = .inr (.inr i) ∧
      E' (Z e' i) = Q (.inr (.inr i)) (.inr (.inr i))) →
    (∀ i, d (Q (.inr (.inr i)) (.inr (.inr i))) v = (m i : ℂ) • v) →
    (∀ i, d' (Q (.inr (.inr i)) (.inr (.inr i))) w = (m i : ℂ) • w) →
    (∀ i j, h j < h i → d (Q i j) v = 0) →
    (∀ i j, h j < h i → d' (Q i j) w = 0) →
    Nonempty (ρ.Equiv σ) := by
  intro h Q Z d d' he he' hvD hwD hvR hwR
  let a : T[r] := .inl ()
  have hodd : Odd (Fintype.card T[r]) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    exact ⟨r, by omega⟩
  let : IsIrreducible (ρ.comp ιₛ[T[r]]) := isIrreducible_typeAOddGrassmannRestriction A a hodd ρ f hf
  let : IsIrreducible (σ.comp ιₛ[T[r]]) := isIrreducible_typeAOddGrassmannRestriction A' a hodd σ f' hf'
  let : ConnectedSpace SO[T[r]] := (pathConnectedSpace_standardSpecialOrthogonal (J := T[r])).connectedSpace
  let y : Fin r ↪ T[r] := ⟨fun i ↦ .inr (.inr i), fun _ _ he ↦ Sum.inr.inj (Sum.inr.inj he)⟩
  have hh (t : T[r]) : h (op[r] t) = -h t := by
    rcases t with u | (i | i) <;>
      simp [h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
  have hz (t : Fin r ⊕ Fin r) : evenDecreasingPairHeight r t ≠ 0 := by
    rcases t with i | i
    · have hi : (i.val : ℝ) < (r : ℝ) := by exact_mod_cast i.isLt
      exact neg_ne_zero.mpr (sub_pos.mpr hi).ne'
    · have hi : (i.val : ℝ) < (r : ℝ) := by exact_mod_cast i.isLt
      exact (sub_pos.mpr hi).ne'
  have hinj : Function.Injective h := by
    rintro (u | a) (v | b) he
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact (hz b he.symm).elim
    · exact (hz a he).elim
    · exact congrArg Sum.inr (evenDecreasingPairHeight_injective r he)
  have hp (i j : Fin r) : y i ≠ op[r] (y j) := fun he ↦ Sum.inr_ne_inl (Sum.inr.inj he)
  have hc (t : T[r]) : (∃ i, y i = t) ∨ (∃ i, op[r] (y i) = t) ∨ op[r] t = t := by
    rcases t with u | (i | i)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  have hZ (i : Fin r) : E' (Z e i) = Q (y i) (y i) := by
    have hsame := eq_grassmann_planeGenerator_of_endpoints (e i) (e' i)
      ((he i).1.trans (he' i).1.symm) ((he i).2.1.trans (he' i).2.1.symm)
    dsimp only [Z]
    rw [hsame]
    exact (he' i).2.2
  obtain ⟨u, _⟩ := exists_orthogonalCompactEquiv_of_same_pairedHighestWeight
    ho[r] h hh hinj y hp hc hV hW (ρ.comp ιₛ[T[r]]) (σ.comp ιₛ[T[r]]) hρ hσ
    E E' (Z e) (fun i ↦ (he i).2.2) hZ v w hv hw (fun i ↦ (m i : ℂ)) hvD hwD hvR hwR
  exact typeAOddGrassmannEquiv_of_specialOrthogonalEquiv A A' a hodd ρ σ f f' hf hf' u

end Langlands.RealCoveringGroups
