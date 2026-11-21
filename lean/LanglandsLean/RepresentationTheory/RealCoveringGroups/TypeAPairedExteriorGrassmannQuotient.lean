import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyHighestWeightOrbits
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorIrreducible
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorQuotientOccurrence

/-! # Prescribed exterior types in paired Grassmannian quotients -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J β : Type*} [Fintype J] [LinearOrder J] [Fintype β] [DecidableEq β]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "W[" q "]" => (⋀[ℂ]^q (J → ℂ))
local notation "V[" q "]" => (W[q] ⊗[ℂ] W[q])
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b

local instance pairedExteriorQuotientRegularity : LieGroup Iₛ (minSmoothness ℝ 3) SO :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance pairedExteriorQuotientTensorGroup (q : ℕ) : AddCommGroup V[q] :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance pairedExteriorQuotientRealModule (q : ℕ) : Module ℝ V[q] :=
  Module.restrictScalars ℝ ℂ _

local instance pairedExteriorQuotientScalarTower (q : ℕ) : IsScalarTower ℝ ℂ V[q] :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The exterior occurrence below the middle degree retains the Cayley
differential in matrix coordinates.

Blueprint: unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
-/
theorem exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt_with_matrix {l : ℕ}
    (opp : J → J) (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p)) (e : Fin l → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (k : ℕ) (hk : k + 1 ≤ l) (hcard : 2 * (k + 1) < Fintype.card J)
    (a : J) (hV : Module.Finite ℂ V[k + 1]) :
    let n : Fin l ↪ J := ⟨opp ∘ p, hopp.injective.comp p.injective⟩
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,a]).toRepresentation.IntertwiningMap (Z[A',a]).toRepresentation,
      Function.Injective f →
      ∃ (C₀ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ)
        (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV (compactExteriorTensorRepresentation (ι := J) (k + 1)))
        (q : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
        (∀ (z : ℂ) (X : 𝔨) (i j : J), (C₀ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
          z * (((2 : ℝ) • ((show ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)) from X) :
            Matrix J J ℝ)) i j : ℝ)) ∧
        (∀ i, c i * c i = -1) ∧
        (∀ i, (C₀.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
          (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
        let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let C := compactExteriorTensorOrbitSpan (k + 1) x
        let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp (C₀.trans F).symm.toLieHom
        Representation.IsIrreducible (k := ℂ) (G := SO) (V := C.toSubmodule) C.toRepresentation ∧
        Representation.IsIrreducible (k := ℂ) (G := K) (V := P.toSubmodule) P.toRepresentation ∧
        (∀ i, D (orthogonalPairingRootVector opp hopp (p i) (p i)) x =
          (typeAExteriorHighestWeight (k + 1) false i : ℂ) • x) ∧
        (∀ i j, h j < h i → D (orthogonalPairingRootVector opp hopp i j) x = 0) ∧
        ∃ z : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' a f),
          Function.Injective z := by
  intro n A A' f hf
  obtain ⟨C₀, hsm, q, c, s, hC₀, hc, hsupp, hrot, hi, hw, hr⟩ :=
    exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_matrix
      opp hopp p h hh hinj hpos hsurj horder e he₀ he₁ F hF b hb heig (k + 1) hk false
      (fun _ ↦ rfl) hV
  have hfirst (i : Fin (k + 1)) : q (i, false) ∉ A' := by
    intro hmem
    rw [(hsupp i).2.1] at hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
    have he : opp (p (Fin.castLE hk j)) = p (s i) := hj
    have heh : -h (p (Fin.castLE hk j)) = h (p (s i)) := by
      rw [← hh, he]
    linarith [hpos (Fin.castLE hk j), hpos (s i)]
  have hsecond (i : Fin (k + 1)) : q (i, true) ∈ A' := by
    have hs : (s i).val < k + 1 := by
      by_contra hn
      exact (hsupp i).1 (by simp [typeAExteriorHighestWeight, hn])
    rw [(hsupp i).2.2]
    exact Finset.mem_map.mpr ⟨⟨(s i).val, hs⟩, Finset.mem_univ _, rfl⟩
  have hA : A.card < k + 1 := by
    rw [card_typeAGrassmannCoordinateBlock]
    exact Nat.lt_succ_self k
  have hI := isIrreducible_typeAOrthogonalExteriorOrbit_of_lt (k + 1) q c hcard hi
  have hpair := typeAExteriorBlockPairing_coordinatePairWedge_ne_zero_of_second A' q c hc hfirst hsecond
  exact ⟨C₀, hsm, q, c, hC₀, hc, hrot, hi, hI, hw, hr,
    exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient_of_pairing_ne_zero
      a A A' k hA hcard.le hV q c hc hpair f hf hI⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- In degree strictly below half the dimension, the prescribed irreducible
exterior orbit occurs in the actual successive Grassmannian quotient.

Blueprint: unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
-/
theorem exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt {l : ℕ}
    (opp : J → J) (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p)) (e : Fin l → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp hopp (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (k : ℕ) (hk : k + 1 ≤ l) (hcard : 2 * (k + 1) < Fintype.card J)
    (a : J) (hV : Module.Finite ℂ V[k + 1]) :
    let n : Fin l ↪ J := ⟨opp ∘ p, hopp.injective.comp p.injective⟩
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,a]).toRepresentation.IntertwiningMap (Z[A',a]).toRepresentation,
      Function.Injective f →
      ∃ (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
        (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV (compactExteriorTensorRepresentation (ι := J) (k + 1)))
        (q : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
        (∀ i, c i * c i = -1) ∧
        (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
          (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
        let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let C := compactExteriorTensorOrbitSpan (k + 1) x
        let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp φ.symm.toLieHom
        Representation.IsIrreducible (k := ℂ) (G := SO) (V := C.toSubmodule) C.toRepresentation ∧
        Representation.IsIrreducible (k := ℂ) (G := K) (V := P.toSubmodule) P.toRepresentation ∧
        (∀ i, D (orthogonalPairingRootVector opp hopp (p i) (p i)) x =
          (typeAExteriorHighestWeight (k + 1) false i : ℂ) • x) ∧
        (∀ i j, h j < h i → D (orthogonalPairingRootVector opp hopp i j) x = 0) ∧
        ∃ z : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' a f),
          Function.Injective z := by
  intro n A A' f hf
  obtain ⟨C₀, hsm, q, c, _, hc, he, hC, hP, hw, hr, z, hz⟩ :=
    exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt_with_matrix
      opp hopp p h hh hinj hpos hsurj horder e he₀ he₁ F hF b hb heig k hk hcard a hV f hf
  exact ⟨C₀.trans F, hsm, q, c, hc, he, hC, hP, hw, hr, z, hz⟩

end Langlands.RealCoveringGroups
