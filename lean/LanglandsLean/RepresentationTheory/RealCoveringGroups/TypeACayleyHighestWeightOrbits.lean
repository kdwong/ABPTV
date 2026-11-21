import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAExteriorHighestWeightOrbits

/-! # Prescribed type A highest weights in the Cayley atlas -/

noncomputable section

open Matrix Module Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)

local notation "Iₛ" => 𝓘(ℝ, ↥S)

local instance cayleyHighestWeightRegularity : LieGroup Iₛ (minSmoothness ℝ 3) ↥SO :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance cayleyHighestWeightTopologicalGroup : IsTopologicalGroup ↥SO :=
  topologicalGroup_of_lieGroup Iₛ ∞

local notation "𝔨" => GroupLieAlgebra Iₛ ↥SO

variable [LinearOrder J]

local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "L[" k "," x "]" => compactExteriorTensorOrbitSpan k x

local instance cayleyHighestWeightRealModule (k : ℕ) : Module ℝ V[k] :=
  Module.restrictScalars ℝ ℂ _
local instance cayleyHighestWeightScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance cayleyHighestWeightOrbitAddCommGroup (k : ℕ) (x : V[k]) :
    AddCommGroup ↥(L[k,x]).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := V[k]) _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The paired Cayley realization retains the matrix comparison and the supporting planes of the wedge.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_matrix {l : ℕ}
    (opp : J → J) (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p))
    (e : Fin l → (Fin 2 ⊕ β) ≃ J)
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
    (k : ℕ) (hk : k ≤ l) (negativeLast : Bool)
    (hε : (∃ x, opp x = x) → negativeLast = false) (hV : Module.Finite ℂ V[k]) :
    ∃ (C : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ)
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV
        (compactExteriorTensorRepresentation (ι := J) k))
      (q : Fin k × Bool ↪ J) (c : Fin k → ℂ) (s : Fin k → Fin l),
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (C (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : Matrix J J ℝ)) i j : ℝ)) ∧
      (∀ i, c i * c i = -1) ∧
      (∀ i, typeAExteriorHighestWeight k negativeLast (s i) ≠ 0 ∧
        q (i, false) = p (s i) ∧ q (i, true) = opp (p (s i))) ∧
      (∀ i, (C.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let P := L[k,x]
      let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp (C.trans F).symm.toLieHom
      Representation.IsIrreducible (k := ℂ) (G := ↥SO) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (orthogonalPairingRootVector opp hopp (p i) (p i)) x =
        (typeAExteriorHighestWeight k negativeLast i : ℂ) • x) ∧
      ∀ i j, h j < h i → D (orthogonalPairingRootVector opp hopp i j) x = 0 := by
  obtain ⟨C, hC, hφ, hrot⟩ :=
    exists_specialOrthogonalCayleyPairedRotations_with_matrix opp hopp p e he₀ he₁ F hF b heig
  let φ := C.trans F
  let Q : SO →* Matrix J J ℂ := (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp
    (Matrix.specialOrthogonalGroup J ℝ).subtype
  have hentry (i j : J) : ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ (fun g : SO ↦ Q g i j) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_entry i j)
  have hrep : matrixExteriorTensorOfDegrees Q Q k k = compactExteriorTensorRepresentation (ι := J) k := by
    apply MonoidHom.ext
    intro g
    rfl
  let hQsm := isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees (I := Iₛ)
    Q Q k k hV hentry hentry
  have hsm : IsSmoothFiniteRepresentation (I := Iₛ) (K := ↥SO) (W := V[k]) hV
      (compactExteriorTensorRepresentation (ι := J) k) := by
    rw [← hrep]
    exact hQsm
  let B := Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)
  let Z (i : Fin l) := rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
    (typeACompactPlaneRotation_zero (e i))
  have hD (i : Fin l) (ST : powersetCard J k × powersetCard J k) :
      complexifiedFiniteRepresentationLieHom hV _ hsm
        (φ.symm (orthogonalPairingRootVector opp hopp (p i) (p i))) (B ST) =
        (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B ST := by
    rw [← hφ i, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    change imaginaryFiniteRepresentationDifferential hV _ hsm (Z i) (B ST) = _
    rw [imaginaryFiniteRepresentationDifferential_apply]
    have he := imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis
      Q k k hV hQsm (typeACompactPlaneRotation (e i))
      (contMDiff_typeACompactPlaneRotation_cayley (e i))
      (typeACompactPlaneRotation_zero (e i)) b p (opp ∘ p) i (hrot i) ST
    simpa only [imaginaryFiniteRepresentationDifferential_apply, hrep] using he
  obtain ⟨q, c, s, hc, hsupport, hi, hw, hr⟩ :=
    exists_typeAExteriorOrbit_isotropicPairs_prescribedHighestWeight_with_support
    (I := Iₛ) hopp p h hh hinj hpos hsurj horder k hk negativeLast hε b φ hV hsm hD hb
  exact ⟨C, hsm, q, c, s, hC, hc, hsupport, hφ, hi, hw, hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- The paired Cayley realization retains the supporting planes of the wedge.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_support {l : ℕ}
    (opp : J → J) (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p))
    (e : Fin l → (Fin 2 ⊕ β) ≃ J)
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
    (k : ℕ) (hk : k ≤ l) (negativeLast : Bool)
    (hε : (∃ x, opp x = x) → negativeLast = false) (hV : Module.Finite ℂ V[k]) :
    ∃ (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV
        (compactExteriorTensorRepresentation (ι := J) k))
      (q : Fin k × Bool ↪ J) (c : Fin k → ℂ) (s : Fin k → Fin l), (∀ i, c i * c i = -1) ∧
      (∀ i, typeAExteriorHighestWeight k negativeLast (s i) ≠ 0 ∧
        q (i, false) = p (s i) ∧ q (i, true) = opp (p (s i))) ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let P := L[k,x]
      let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp φ.symm.toLieHom
      Representation.IsIrreducible (k := ℂ) (G := ↥SO) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (orthogonalPairingRootVector opp hopp (p i) (p i)) x =
        (typeAExteriorHighestWeight k negativeLast i : ℂ) • x) ∧
      ∀ i j, h j < h i → D (orthogonalPairingRootVector opp hopp i j) x = 0 := by
  obtain ⟨C, hsm, q, c, s, _, hc, hs, hrot, hi, hw, hr⟩ :=
    exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_matrix
      opp hopp p h hh hinj hpos hsurj horder e he₀ he₁ F hF b hb heig k hk negativeLast hε hV
  exact ⟨C.trans F, hsm, q, c, s, hc, hs, hrot, hi, hw, hr⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The prescribed exterior highest weights are realized in the Cayley atlas.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight {l : ℕ}
    (opp : J → J) (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p))
    (e : Fin l → (Fin 2 ⊕ β) ≃ J)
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
    (k : ℕ) (hk : k ≤ l) (negativeLast : Bool)
    (hε : (∃ x, opp x = x) → negativeLast = false) (hV : Module.Finite ℂ V[k]) :
    ∃ (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV
        (compactExteriorTensorRepresentation (ι := J) k))
      (q : Fin k × Bool ↪ J) (c : Fin k → ℂ), (∀ i, c i * c i = -1) ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp hopp (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let P := L[k,x]
      let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp φ.symm.toLieHom
      Representation.IsIrreducible (k := ℂ) (G := ↥SO) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (orthogonalPairingRootVector opp hopp (p i) (p i)) x =
        (typeAExteriorHighestWeight k negativeLast i : ℂ) • x) ∧
      ∀ i j, h j < h i → D (orthogonalPairingRootVector opp hopp i j) x = 0 := by
  obtain ⟨φ, hsm, q, c, _, hc, _, hφ, hi, hw, hr⟩ :=
    exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_support
      opp hopp p h hh hinj hpos hsurj horder e he₀ he₁ F hF b hb heig k hk negativeLast hε hV
  exact ⟨φ, hsm, q, c, hc, hφ, hi, hw, hr⟩

end Langlands.RealCoveringGroups
