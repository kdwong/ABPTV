import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannCommonSummand

/-! # Matching highest-weight profiles in even orthogonal Grassmannians -/

noncomputable section

open Matrix Module Representation LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Fin (r + 1) ⊕ Fin (r + 1))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "S[" J "]" => LieSubalgebra.toSubmodule (so J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥S[J])
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "L[" op "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op)
local notation "ιₛ[" U "]" => ((GeneralLinearGroup.det.comp (K[U]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))
local notation "Planes[" r "]" => (Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- Orthogonal Grassmannian types with canonical paired weights that
agree up to the sign of the final coordinate are equivalent.

Blueprint: unitary_shimura.type_a_even_grassmann_matching_profiles
-/
theorem exists_typeAEvenGrassmannOrthogonalEquiv_of_matching_profiles
    (r q q' : ℕ) (hq : q ≤ r + 1) (hq' : q' ≤ r + 1)
    {V V' W W' : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [Module ℝ V'] [IsScalarTower ℝ ℂ V']
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    [AddCommGroup W'] [Module ℂ W'] [Module ℝ W'] [IsScalarTower ℝ ℂ W']
    (hV : Module.Finite ℂ V) (hV' : Module.Finite ℂ V')
    (hW : Module.Finite ℂ W) (hW' : Module.Finite ℂ W')
    (ρ : Representation ℂ K[T[r]] V) [IsIrreducible ρ]
    (σ : Representation ℂ K[T[r]] V') [IsIrreducible σ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (hσ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV' (σ.comp ιₛ[T[r]]))
    (τ : Representation ℂ SO[T[r]] W) [IsIrreducible τ]
    (τ' : Representation ℂ SO[T[r]] W') [IsIrreducible τ']
    (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ)
    (hτ' : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW' τ')
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T[r]])) (hj : Function.Injective j)
    (k : τ'.IntertwiningMap (σ.comp ιₛ[T[r]])) (hk : Function.Injective k)
    (e e' : Planes[r]) (E : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[op[r]])
    (φ' : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
    (hφ' : ∀ (z : ℂ) (X : 𝔨[T[r]]) (a b : T[r]), (φ' (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) a b =
      z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) a b : ℝ))
    (F' : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[op[r]])
    (hF' : ∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * (F' X : Matrix T[r] T[r] ℂ))
    (v : W) (w : W') (hv : v ≠ 0) (hw : w ≠ 0) (m n : Fin (r + 1) → ℤ) :
    let h := evenDecreasingPairHeight (r + 1)
    let Q := orthogonalPairingRootVector op[r] ho[r]
    let Z (t : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
      (typeACompactPlaneRotation (t i)) (typeACompactPlaneRotation_zero (t i))
    let E' := φ'.trans F'
    let d := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp E.symm.toLieHom
    let d' := (complexifiedFiniteRepresentationLieHom hW' τ' hτ').comp E'.symm.toLieHom
    (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ E (Z e i) = Q (.inr i) (.inr i)) →
    (∀ i, e' i (.inl 0) = .inl i ∧ e' i (.inl 1) = .inr i ∧ E' (Z e' i) = Q (.inr i) (.inr i)) →
    (∀ i, d (Q (.inr i) (.inr i)) v = (m i : ℂ) • v) →
    (∀ i, d' (Q (.inr i) (.inr i)) w = (n i : ℂ) • w) →
    (∀ i j, h j < h i → d (Q i j) v = 0) →
    (∀ i j, h j < h i → d' (Q i j) w = 0) →
    (∀ i, i ≠ Fin.last r → m i = n i) → |m (Fin.last r)| = |n (Fin.last r)| →
    let x : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let B := typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock x hq)
    let B' := typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock x hq')
    let P := coind B.subtype (Representation.trivial ℂ B ℂ)
    let P' := coind B'.subtype (Representation.trivial ℂ B' ℂ)
    ∀ (f : ρ.IntertwiningMap P) (f' : σ.IntertwiningMap P'), f ≠ 0 → f' ≠ 0 →
      Nonempty (ρ.Equiv σ) := by
  intro h Q Z E' d d' he he' hvD hwD hvR hwR hm hn x B B' P P' f f' hf hf'
  have hZ (i : Fin (r + 1)) : E (Z e i) = Q (.inr i) (.inr i) := (he i).2.2
  have hZ' (i : Fin (r + 1)) : E' (Z e i) = Q (.inr i) (.inr i) := by
    have heq := eq_grassmann_planeGenerator_of_endpoints (e i) (e' i)
      ((he i).1.trans (he' i).1.symm) ((he i).2.1.trans (he' i).2.1.symm)
    change E' (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
      (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) = _
    rw [heq]
    exact (he' i).2.2
  let : ConnectedSpace SO[T[r]] :=
    (pathConnectedSpace_standardSpecialOrthogonal (J := T[r])).connectedSpace
  let y : Fin (r + 1) ↪ T[r] := ⟨Sum.inr, Sum.inr_injective⟩
  have hh (i : T[r]) : h (op[r] i) = -h i := by
    rcases i with i | i <;> simp [h, evenDecreasingPairHeight, orthogonalEvenOpposite]
  have hsep (i j : Fin (r + 1)) : y i ≠ op[r] (y j) := Sum.inr_ne_inl
  have hcov (i : T[r]) : (∃ k, y k = i) ∨ (∃ k, op[r] (y k) = i) ∨ op[r] i = i := by
    rcases i with i | i
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  have hfinish (υ : Representation ℂ SO[T[r]] W') (hI : IsIrreducible υ)
      (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW' υ)
      (k' : υ.IntertwiningMap (σ.comp ιₛ[T[r]])) (hk' : Function.Injective k') :
      let D := (complexifiedFiniteRepresentationLieHom hW' υ hs).comp E'.symm.toLieHom
      (∀ i, D (Q (.inr i) (.inr i)) w = (m i : ℂ) • w) →
      (∀ i j, h j < h i → D (Q i j) w = 0) →
      Nonempty (ρ.Equiv σ) := by
    intro D hDw hDr
    let : IsIrreducible υ := hI
    obtain ⟨u, _⟩ := exists_orthogonalCompactEquiv_of_same_pairedHighestWeight ho[r] h hh
      (evenDecreasingPairHeight_injective (r + 1)) y hsep hcov hW hW' τ υ hτ hs
      E E' (Z e) hZ hZ' v w hv hw (fun i ↦ (m i : ℂ)) hvD hDw hvR hDr
    exact exists_typeAEvenGrassmannOrthogonalEquiv_of_common_summand
      r q q' hq hq' hV hV' hW ρ σ hρ hσ τ j hj
      (k'.comp u.toIntertwiningMap) (hk'.comp u.injective) f f' hf hf'
  rcases abs_eq_abs.mp hn with heq | hneg
  · have hmn : n = m := funext fun i ↦ by
      by_cases hi : i = Fin.last r
      · simpa only [hi] using heq.symm
      · exact (hm i hi).symm
    exact hfinish τ' inferInstance hτ' k hk (hmn ▸ hwD) hwR
  · let υ : Representation ℂ SO[T[r]] W' := τ'.comp
      (typeASpecialOrthogonalCoordinateConjugation (.inr (Fin.last r) : T[r])).toMonoidHom
    obtain ⟨hs, k', hI, hk', _, hD, hR⟩ :=
      typeAEvenPairedHighestWeight_reflected_summand r hV' hW' σ hσ τ' hτ' k hk φ' hφ' F' hF'
        n w hw hwD hwR
    apply hfinish υ hI hs k' hk'
    · intro i
      have hi : (if i = Fin.last r then -n i else n i) = m i := by
        by_cases hz : i = Fin.last r
        · subst i
          exact (if_pos rfl).trans hneg.symm
        · exact (if_neg hz).trans (hm i hz).symm
      simpa only [hi] using hD i
    · exact hR

end Langlands.RealCoveringGroups
