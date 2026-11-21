import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedExteriorGrassmannQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenExteriorOrbitReflection

/-! # The middle exterior orbit in the even Grassmannian quotient -/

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
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "W[" J "," k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" J "," k "]" => (W[J,k] ⊗[ℂ] W[J,k])
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b

local instance middleExteriorQuotientOrder (r : ℕ) : LinearOrder T[r] :=
  inferInstanceAs (LinearOrder (Fin (r + 1) ⊕ₗ Fin (r + 1)))

local instance middleExteriorQuotientRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance middleExteriorQuotientTensorGroup {J : Type*} (k : ℕ) : AddCommGroup V[J,k] :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance middleExteriorQuotientRealModule {J : Type*} (k : ℕ) : Module ℝ V[J,k] :=
  Module.restrictScalars ℝ ℂ _

local instance middleExteriorQuotientScalarTower {J : Type*} (k : ℕ) : IsScalarTower ℝ ℂ V[J,k] :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
theorem exists_typeAEvenMiddleExteriorWithBlockPairing (r : ℕ)
    (hV : Module.Finite ℂ V[T[r],r + 1]) :
    let n : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let a : T[r] := .inr (Fin.last r)
    let A' := typeAGrassmannCoordinateBlock n (le_refl (r + 1))
    ∃ (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
      (F : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[r])
      (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV
        (compactExteriorTensorRepresentation (ι := T[r]) (r + 1)))
      (e : Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
      (p : Fin (r + 1) × Bool ↪ T[r]) (c : Fin (r + 1) → ℂ),
      (∀ i, c i * c i = -1) ∧
      (∀ (z : ℂ) (X : 𝔨[T[r]]) (i j : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) i j : ℝ)) ∧
      (∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
        orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ)) ∧
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let h := evenDecreasingPairHeight (r + 1)
      let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp (φ.trans F).symm.toLieHom
      let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
      let y := typeAOrthogonalExteriorTensorRepresentation (r + 1) (typeAOrthogonalReflection a) x
      let C := compactExteriorTensorOrbitSpan (r + 1) x
      let C' := compactExteriorTensorOrbitSpan (r + 1) y
      let P := typeAOrthogonalExteriorOrbit (r + 1) x
      (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
        (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
          (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) = Q (.inr i) (.inr i)) ∧
      (∀ i, D (Q (.inr i) (.inr i)) x = (2 : ℂ) • x) ∧
      (∀ i j, h j < h i → D (Q i j) x = 0) ∧
      (∀ i, D (Q (.inr i) (.inr i)) y = (if i = Fin.last r then (-2 : ℂ) else 2) • y) ∧
      (∀ i j, h j < h i → D (Q i j) y = 0) ∧
      Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C.toSubmodule) C.toRepresentation ∧
      Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C'.toSubmodule) C'.toRepresentation ∧
      ¬ Nonempty (C.toRepresentation.Equiv C'.toRepresentation) ∧
      Representation.IsIrreducible (k := ℂ) (G := K[T[r]]) (V := P.toSubmodule) P.toRepresentation ∧
      typeAExteriorBlockPairing A' (r + 1) x ≠ 0 := by
  intro n a A'
  let b : Fin (r + 1) ↪ T[r] := ⟨Sum.inr, Sum.inr_injective⟩
  let h := evenDecreasingPairHeight (r + 1)
  let Q := orthogonalPairingRootVector op[r] ho[r]
  obtain ⟨F, B, hF, hdiag, hb, heig⟩ :=
    exists_orthogonalEvenPairedPlaneCoordinates_with_matrix (κ := Fin (r + 1))
  choose e he₀ he₁ using fun i : Fin (r + 1) ↦
    exists_typeA_planeIndexEquiv (Sum.inl i : T[r]) (Sum.inr i) Sum.inl_ne_inr
  have hh (t : T[r]) : h (op[r] t) = -h t := by
    rcases t with i | i <;> simp [h, evenDecreasingPairHeight, orthogonalEvenOpposite]
  have hpos (i : Fin (r + 1)) : 0 < h (b i) := by
    have hi : (i.val : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    exact sub_pos.mpr hi
  have hsurj (t : T[r]) (ht : 0 < h t) : ∃ i, b i = t := by
    rcases t with i | i
    · exact (not_lt_of_ge (neg_nonpos.mpr (hpos i).le) ht).elim
    · exact ⟨i, rfl⟩
  have horder : StrictAnti (h ∘ b) := by
    intro i j hij
    have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact sub_lt_sub_left hi _
  obtain ⟨φ, hs, p, c, s, hφ, hc, hsupport, hrot, hI, hw, hr⟩ :=
    exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_matrix
      op[r] ho[r] b h hh (evenDecreasingPairHeight_injective (r + 1))
      hpos hsurj horder
      e he₀ he₁ F hdiag B hb heig (r + 1) le_rfl false (fun _ ↦ rfl) hV
  let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
  let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp (φ.trans F).symm.toLieHom
  let Y (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
    (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
  have hp₀ (i : Fin (r + 1)) : p (i, false) ∉ A' := by
    intro hmem
    rw [(hsupport i).2.1] at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
    exact Sum.inl_ne_inr hj
  have hp₁ (i : Fin (r + 1)) : p (i, true) ∈ A' := by
    rw [(hsupport i).2.2]
    exact Finset.mem_map.mpr ⟨s i, Finset.mem_univ _, rfl⟩
  have hpair := typeAExteriorBlockPairing_coordinatePairWedge_ne_zero_of_second A' p c hc hp₀ hp₁
  have hx : x ≠ 0 := by
    intro he
    apply hpair
    change typeAExteriorBlockPairing A' (r + 1) x = 0
    rw [he, map_zero]
  have hm (i : Fin (r + 1)) : typeAExteriorHighestWeight (r + 1) false i = 2 := by
    simp [typeAExteriorHighestWeight, i.isLt]
  have hw' : ∀ i, D (Q (.inr i) (.inr i)) x = ((2 : ℤ) : ℂ) • x := by
    intro i
    have hi := hw i
    change D (Q (.inr i) (.inr i)) x = (typeAExteriorHighestWeight (r + 1) false i : ℂ) • x at hi
    rwa [hm] at hi
  obtain ⟨hI', hne, hP⟩ := typeAEvenExteriorOrbit_reflected_of_nonzero_last r (r + 1) x hx hV
    hs φ hφ F hF Y (fun _ ↦ 2) (by decide) hrot hw' hr hI
  let ρ := typeAOrthogonalExteriorTensorRepresentation (J := T[r]) (r + 1)
  let iSO : SO[T[r]] →* K[T[r]] :=
    ((GeneralLinearGroup.det.comp (K[T[r]]).subtype).ker.subtype).comp
      (typeASpecialOrthogonalToDeterminantKernel (J := T[r]))
  have hs₀ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp iSO) := hs
  obtain ⟨_, hyw, hyr⟩ := typeAEvenPairedHighestWeight_reflection r hV ρ hs₀ φ hφ F hF
    (fun _ ↦ 2) x hx hw' hr
  let y := ρ (typeAOrthogonalReflection a) x
  have hyD (i : Fin (r + 1)) : D (Q (.inr i) (.inr i)) y =
      ((if i = Fin.last r then (-2 : ℤ) else 2 : ℤ) : ℂ) • y := hyw i
  refine ⟨φ, F, hs, e, p, c, hc, hφ, hF, fun i ↦ ⟨he₀ i, he₁ i, hrot i⟩,
    fun i ↦ by simpa only [Int.cast_ofNat] using hw' i, hr, ?_, hyr, hI, hI', hne, hP, hpair⟩
  intro i
  change D (Q (.inr i) (.inr i)) y = (if i = Fin.last r then (-2 : ℂ) else 2) • y
  by_cases hi : i = Fin.last r
  · simpa only [if_pos hi, Int.cast_neg, Int.cast_ofNat] using hyD i
  · simpa only [if_neg hi, Int.cast_ofNat] using hyD i

set_option maxHeartbeats 3300000 in
/-- The two connected middle exterior types form the irreducible orthogonal
type in the actual quotient of the even middle Grassmannian.

Blueprint: unitary_shimura.type_a_even_middle_exterior_quotient
-/
theorem exists_typeAEvenMiddleExteriorGrassmannQuotient (r : ℕ)
    (hV : Module.Finite ℂ V[T[r],r + 1]) :
    let n : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let a : T[r] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock n (Nat.le_succ r)
    let A' := typeAGrassmannCoordinateBlock n (le_refl (r + 1))
    ∀ f : (Z[A,a]).toRepresentation.IntertwiningMap (Z[A',a]).toRepresentation,
      Function.Injective f →
      ∃ (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
        (F : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[r])
        (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV
          (compactExteriorTensorRepresentation (ι := T[r]) (r + 1)))
        (e : Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
        (p : Fin (r + 1) × Bool ↪ T[r]) (c : Fin (r + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        (∀ (z : ℂ) (X : 𝔨[T[r]]) (i j : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) i j =
          z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) i j : ℝ)) ∧
        (∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
          orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ)) ∧
        let Q := orthogonalPairingRootVector op[r] ho[r]
        let h := evenDecreasingPairHeight (r + 1)
        let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp (φ.trans F).symm.toLieHom
        let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
        let y := typeAOrthogonalExteriorTensorRepresentation (r + 1) (typeAOrthogonalReflection a) x
        let C := compactExteriorTensorOrbitSpan (r + 1) x
        let C' := compactExteriorTensorOrbitSpan (r + 1) y
        let P := typeAOrthogonalExteriorOrbit (r + 1) x
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
          (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) = Q (.inr i) (.inr i)) ∧
        (∀ i, D (Q (.inr i) (.inr i)) x = (2 : ℂ) • x) ∧
        (∀ i j, h j < h i → D (Q i j) x = 0) ∧
        (∀ i, D (Q (.inr i) (.inr i)) y = (if i = Fin.last r then (-2 : ℂ) else 2) • y) ∧
        (∀ i j, h j < h i → D (Q i j) y = 0) ∧
        Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C.toSubmodule) C.toRepresentation ∧
        Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C'.toSubmodule) C'.toRepresentation ∧
        ¬ Nonempty (C.toRepresentation.Equiv C'.toRepresentation) ∧
        Representation.IsIrreducible (k := ℂ) (G := K[T[r]]) (V := P.toSubmodule) P.toRepresentation ∧
        ∃ z : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' a f),
          Function.Injective z := by
  intro n a A A' f hf
  obtain ⟨φ, F, hs, e, p, c, hc, hφ, hF, hrot, hw, hr, hyw, hyr, hI, hI', hne, hP, hpair⟩ :=
    exists_typeAEvenMiddleExteriorWithBlockPairing r hV
  have hA : A.card < r + 1 := by
    rw [card_typeAGrassmannCoordinateBlock]
    exact Nat.lt_succ_self r
  have hn : 2 * (r + 1) ≤ Fintype.card T[r] := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hz := exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient_of_pairing_ne_zero
    (J := T[r]) a A A' r hA hn hV p c hc hpair f hf hP
  exact ⟨φ, F, hs, e, p, c, hc, hφ, hF, hrot, hw, hr, hyw, hyr, hI, hI', hne, hP, hz⟩

end Langlands.RealCoveringGroups
