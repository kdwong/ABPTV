import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenMiddleExteriorQuotient

/-! # Exterior occurrences in even successive Grassmannian quotients -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Fin (r + 1) ⊕ Fin (r + 1))
local notation "Tₗ[" l "]" => (Fin l ⊕ Fin l)
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "Planes[" r "]" => (Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
local notation "opₗ[" l "]" => (orthogonalEvenOpposite (ι := Fin l))
local notation "hoₗ[" l "]" => (orthogonalEvenOpposite_involutive (ι := Fin l))
local notation "Lₗ[" l "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opₗ[l])
local notation "Planesₗ[" l "]" => (Fin l → (Fin 2 ⊕ Fin (Fintype.card Tₗ[l] - 2)) ≃ Tₗ[l])
local notation "W[" J "," q "]" => (⋀[ℂ]^q (J → ℂ))
local notation "V[" J "," q "]" => (W[J,q] ⊗[ℂ] W[J,q])
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b

local instance evenExteriorGrassmannOrder (l : ℕ) : LinearOrder Tₗ[l] :=
  inferInstanceAs (LinearOrder (Fin l ⊕ₗ Fin l))

local instance evenExteriorGrassmannRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance evenExteriorGrassmannTensorGroup {J : Type*} (q : ℕ) : AddCommGroup V[J,q] :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance evenExteriorGrassmannTensorReal {J : Type*} (q : ℕ) : Module ℝ V[J,q] :=
  Module.restrictScalars ℝ ℂ _

local instance evenExteriorGrassmannTensorTower {J : Type*} (q : ℕ) : IsScalarTower ℝ ℂ V[J,q] :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option maxHeartbeats 3600000 in
private theorem exists_typeAEvenExteriorGrassmannQuotient_of_lt (l k : ℕ) (hk : k + 1 ≤ l) (hk₀ : k + 1 < l)
    (b : Tₗ[l])
    (hV : Module.Finite ℂ V[Tₗ[l],k + 1]) :
    let n : Fin l ↪ Tₗ[l] := ⟨Sum.inl, Sum.inl_injective⟩
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation,
      Function.Injective f →
      let h := evenDecreasingPairHeight l
      let Q := orthogonalPairingRootVector opₗ[l] hoₗ[l]
      let Z (e : Planesₗ[l]) (i : Fin l) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[Tₗ[l]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      ∃ (φ : (ℂ ⊗[ℝ] 𝔨[Tₗ[l]]) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so Tₗ[l] ℂ)
        (F : LieAlgebra.Orthogonal.so Tₗ[l] ℂ ≃ₗ⁅ℂ⁆ Lₗ[l])
        (hs : IsSmoothFiniteRepresentation (I := Iₛ[Tₗ[l]]) hV
          (compactExteriorTensorRepresentation (ι := Tₗ[l]) (k + 1)))
        (e : Planesₗ[l]) (p : Fin (k + 1) × Bool ↪ Tₗ[l]) (c : Fin (k + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        (∀ (z : ℂ) (X : 𝔨[Tₗ[l]]) (i j : Tₗ[l]), (φ (z ⊗ₜ[ℝ] X) : Matrix Tₗ[l] Tₗ[l] ℂ) i j =
          z * (((2 : ℝ) • ((show ↥(LieSubalgebra.toSubmodule
            (LieAlgebra.Orthogonal.so Tₗ[l] ℝ)) from X) : Matrix Tₗ[l] Tₗ[l] ℝ)) i j : ℝ)) ∧
        (∀ X : LieAlgebra.Orthogonal.so Tₗ[l] ℂ, (X : Matrix Tₗ[l] Tₗ[l] ℂ) * orthogonalIsotropicChange =
          orthogonalIsotropicChange * (F X : Matrix Tₗ[l] Tₗ[l] ℂ)) ∧
        let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let C := compactExteriorTensorOrbitSpan (k + 1) x
        let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp (φ.trans F).symm.toLieHom
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ (φ.trans F) (Z e i) = Q (.inr i) (.inr i)) ∧
        Representation.IsIrreducible (k := ℂ) (G := SO[Tₗ[l]]) (V := C.toSubmodule) C.toRepresentation ∧
        Representation.IsIrreducible (k := ℂ) (G := K[Tₗ[l]]) (V := P.toSubmodule) P.toRepresentation ∧
        (∀ i, D (Q (.inr i) (.inr i)) x = (typeAExteriorHighestWeight (k + 1) false i : ℂ) • x) ∧
        (∀ i j, h j < h i → D (Q i j) x = 0) ∧
        ∃ z : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f),
          Function.Injective z := by
  intro n A A' f hf h Q Z
  let a : Fin l ↪ Tₗ[l] := ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨F, B, hF, hdiag, hb, heig⟩ :=
    exists_orthogonalEvenPairedPlaneCoordinates_with_matrix (κ := Fin l)
  choose e he₀ he₁ using fun i : Fin l ↦
    exists_typeA_planeIndexEquiv (n i) (a i) (show n i ≠ a i from Sum.inl_ne_inr)
  have hh (t : Tₗ[l]) : h (opₗ[l] t) = -h t := by
    rcases t with i | i <;> simp [h, evenDecreasingPairHeight, orthogonalEvenOpposite]
  have hpositive (i : Fin l) : 0 < h (a i) := by
    have hi : (i.val : ℝ) < (l : ℝ) := by exact_mod_cast i.isLt
    exact sub_pos.mpr hi
  have hsurj (t : Tₗ[l]) (ht : 0 < h t) : ∃ i, a i = t := by
    rcases t with i | i
    · exact (not_lt_of_ge (neg_nonpos.mpr (hpositive i).le) ht).elim
    · exact ⟨i, rfl⟩
  have horder : StrictAnti (h ∘ a) := by
    intro i j hij
    have hi : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact sub_lt_sub_left hi _
  have hdim : 2 * (k + 1) < Fintype.card Tₗ[l] := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨φ, hs, p, c, hφ, hc, hr, hIC, hIP, hw, hp, z, hz⟩ :=
    exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt_with_matrix opₗ[l] hoₗ[l] a h hh
      (evenDecreasingPairHeight_injective l) hpositive hsurj horder e he₀ he₁
      F hdiag B hb heig k hk hdim b hV f hf
  exact ⟨φ, F, hs, e, p, c, hc, hφ, hF, fun i ↦ ⟨he₀ i, he₁ i, hr i⟩, hIC, hIP, hw, hp, z, hz⟩

set_option maxHeartbeats 3200000 in
/-- The even exterior occurrences retain the Cayley differential and the
isotropic matrix change of basis.

Blueprint: unitary_shimura.type_a_even_exterior_grassmann_quotient
-/
theorem exists_typeAEvenExteriorGrassmannQuotient_with_matrix (r k : ℕ) (hk : k + 1 ≤ r + 1)
    (hV : Module.Finite ℂ V[T[r],k + 1]) :
    let n : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let b : T[r] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation,
      Function.Injective f →
      let h := evenDecreasingPairHeight (r + 1)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      ∃ (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so T[r] ℂ)
        (F : LieAlgebra.Orthogonal.so T[r] ℂ ≃ₗ⁅ℂ⁆ L[r])
        (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV
          (compactExteriorTensorRepresentation (ι := T[r]) (k + 1)))
        (e : Planes[r]) (p : Fin (k + 1) × Bool ↪ T[r]) (c : Fin (k + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        (∀ (z : ℂ) (X : 𝔨[T[r]]) (i j : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) i j =
          z * (((2 : ℝ) • ((show ↥(LieSubalgebra.toSubmodule
            (LieAlgebra.Orthogonal.so T[r] ℝ)) from X) : Matrix T[r] T[r] ℝ)) i j : ℝ)) ∧
        (∀ X : LieAlgebra.Orthogonal.so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
          orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ)) ∧
        let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let C := compactExteriorTensorOrbitSpan (k + 1) x
        let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp (φ.trans F).symm.toLieHom
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ (φ.trans F) (Z e i) = Q (.inr i) (.inr i)) ∧
        Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C.toSubmodule) C.toRepresentation ∧
        Representation.IsIrreducible (k := ℂ) (G := K[T[r]]) (V := P.toSubmodule) P.toRepresentation ∧
        (∀ i, D (Q (.inr i) (.inr i)) x = (typeAExteriorHighestWeight (k + 1) false i : ℂ) • x) ∧
        (∀ i j, h j < h i → D (Q i j) x = 0) ∧
        ∃ z : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f),
          Function.Injective z := by
  intro n b A A' f hf h Q Z
  by_cases hkr : k = r
  · subst k
    obtain ⟨φ, F, hs, e, p, c, hc, hφ, hF, he, hw, hr, _, _, hIC, _, _, hIP, z, hz⟩ :=
      exists_typeAEvenMiddleExteriorGrassmannQuotient r hV f hf
    refine ⟨φ, F, hs, e, p, c, hc, hφ, hF, he, hIC, hIP, ?_, hr, z, hz⟩
    intro i
    simpa only [typeAExteriorHighestWeight, if_pos i.isLt, Bool.false_eq_true, false_and, if_false,
      Int.cast_ofNat] using hw i
  · exact exists_typeAEvenExteriorGrassmannQuotient_of_lt (r + 1) k hk (by omega) b hV f hf

set_option maxHeartbeats 3000000 in
/-- The prescribed exterior type occurs in every even successive
Grassmannian quotient, including the middle quotient.

Blueprint: unitary_shimura.type_a_even_exterior_grassmann_quotient
-/
theorem exists_typeAEvenExteriorGrassmannQuotient (r k : ℕ) (hk : k + 1 ≤ r + 1)
    (hV : Module.Finite ℂ V[T[r],k + 1]) :
    let n : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let b : T[r] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation,
      Function.Injective f →
      let h := evenDecreasingPairHeight (r + 1)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      ∃ (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r])
        (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV
          (compactExteriorTensorRepresentation (ι := T[r]) (k + 1)))
        (e : Planes[r]) (p : Fin (k + 1) × Bool ↪ T[r]) (c : Fin (k + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let C := compactExteriorTensorOrbitSpan (k + 1) x
        let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp φ.symm.toLieHom
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ φ (Z e i) = Q (.inr i) (.inr i)) ∧
        Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C.toSubmodule) C.toRepresentation ∧
        Representation.IsIrreducible (k := ℂ) (G := K[T[r]]) (V := P.toSubmodule) P.toRepresentation ∧
        (∀ i, D (Q (.inr i) (.inr i)) x = (typeAExteriorHighestWeight (k + 1) false i : ℂ) • x) ∧
        (∀ i j, h j < h i → D (Q i j) x = 0) ∧
        ∃ z : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f),
          Function.Injective z := by
  intro n b A A' f hf h Q Z
  obtain ⟨φ, F, hs, e, p, c, hc, _, _, he, hIC, hIP, hw, hr, z, hz⟩ :=
    exists_typeAEvenExteriorGrassmannQuotient_with_matrix r k hk hV f hf
  exact ⟨φ.trans F, hs, e, p, c, hc, he, hIC, hIP, hw, hr, z, hz⟩

end Langlands.RealCoveringGroups
