import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorIrreducible
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannOrthogonalTypes

/-! # Reflection of even exterior orbit spans -/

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

local instance evenExteriorOrbitReflectionOrder (r : ℕ) : LinearOrder T[r] :=
  inferInstanceAs (LinearOrder (Fin (r + 1) ⊕ₗ Fin (r + 1)))

local instance evenExteriorOrbitReflectionRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance evenExteriorOrbitReflectionTensorGroup {J : Type*} (k : ℕ) : AddCommGroup V[J,k] :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance evenExteriorOrbitReflectionRealModule {J : Type*} (k : ℕ) : Module ℝ V[J,k] :=
  Module.restrictScalars ℝ ℂ _

local instance evenExteriorOrbitReflectionScalarTower {J : Type*} (k : ℕ) : IsScalarTower ℝ ℂ V[J,k] :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A nonzero final highest-weight coordinate makes the two reflected
connected exterior orbits inequivalent.

Blueprint: unitary_shimura.type_a_even_middle_exterior_quotient
-/
theorem typeAEvenExteriorOrbit_reflected_of_nonzero_last
    (r k : ℕ) (x : V[T[r],k]) (hx : x ≠ 0) (hV : Module.Finite ℂ V[T[r],k])
    (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV
      (compactExteriorTensorRepresentation (ι := T[r]) k))
    (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
    (hφ : ∀ (z : ℂ) (X : 𝔨[T[r]]) (a b : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) a b =
      z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) a b : ℝ))
    (F : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[r])
    (hF : ∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ))
    (Y : Fin (r + 1) → ℂ ⊗[ℝ] 𝔨[T[r]]) (m : Fin (r + 1) → ℤ)
    (hm : m (Fin.last r) ≠ 0) :
    let Q := orthogonalPairingRootVector op[r] ho[r]
    let h := evenDecreasingPairHeight (r + 1)
    let D := (complexifiedFiniteRepresentationLieHom hV _ hs).comp (φ.trans F).symm.toLieHom
    (∀ i, (φ.trans F) (Y i) = Q (.inr i) (.inr i)) →
    (∀ i, D (Q (.inr i) (.inr i)) x = (m i : ℂ) • x) →
    (∀ i j, h j < h i → D (Q i j) x = 0) →
    let C := compactExteriorTensorOrbitSpan k x
    let g := typeAOrthogonalReflection (.inr (Fin.last r) : T[r])
    let y := typeAOrthogonalExteriorTensorRepresentation k g x
    let C' := compactExteriorTensorOrbitSpan k y
    let P := typeAOrthogonalExteriorOrbit k x
    Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C.toSubmodule) C.toRepresentation →
      Representation.IsIrreducible (k := ℂ) (G := SO[T[r]]) (V := C'.toSubmodule) C'.toRepresentation ∧
      ¬ Nonempty (C.toRepresentation.Equiv C'.toRepresentation) ∧
      Representation.IsIrreducible (k := ℂ) (G := K[T[r]]) (V := P.toSubmodule) P.toRepresentation := by
  intro Q h D hrot hw hr C g y C' P hI
  let := hV
  let := hI
  let ρ := typeAOrthogonalExteriorTensorRepresentation (J := T[r]) k
  let iSO : SO[T[r]] →* K[T[r]] :=
    ((GeneralLinearGroup.det.comp (K[T[r]]).subtype).ker.subtype).comp
      (typeASpecialOrthogonalToDeterminantKernel (J := T[r]))
  let ρ₀ : Representation ℂ SO[T[r]] V[T[r],k] := MonoidHom.comp ρ iSO
  have hρ : ρ₀ = compactExteriorTensorRepresentation k :=
    MonoidHom.ext fun t ↦ typeAOrthogonalExteriorTensor_apply_specialOrthogonal k t
  have hs₀ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV ρ₀ := hρ.symm ▸ hs
  let U := ↥C.toSubmodule
  let : Module ℝ U := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ _
  let τ := C.toRepresentation
  let j : τ.IntertwiningMap ρ₀ :=
    ⟨C.toSubmodule.subtype, fun t ↦ LinearMap.ext fun w ↦ by
      change compactExteriorTensorRepresentation k t w.val = ρ₀ t w.val
      rw [hρ]⟩
  have hj : Function.Injective j := Subtype.val_injective
  let hU := Module.Finite.of_injective j.toLinearMap hj
  let hτ := isSmoothFiniteRepresentation_of_injective_intertwining
    hV hU ρ₀ τ hs₀ j.toLinearMap hj (j.isIntertwining τ ρ₀)
  let v : U := ⟨x, Submodule.subset_span ⟨1, (congrArg (fun f ↦ f x)
    ((compactExteriorTensorRepresentation (ι := T[r]) k).map_one)).trans rfl⟩⟩
  have hv : v ≠ 0 := fun e ↦ hx (congrArg Subtype.val e)
  let d := (complexifiedFiniteRepresentationLieHom hU τ hτ).comp (φ.trans F).symm.toLieHom
  have hjD (A : L[r]) : j (d A v) = D A x := by
    have hdiff (σ : Representation ℂ SO[T[r]] V[T[r],k])
        (hσ : σ = compactExteriorTensorRepresentation k)
        (hsσ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV σ) :
        complexifiedFiniteRepresentationDifferential hV σ hsσ ((φ.trans F).symm A) x = D A x := by
      subst σ
      rfl
    exact (complexifiedFiniteRepresentationDifferential_natural_of_intertwining
      hV hU ρ₀ τ hs₀ hτ j.toLinearMap (j.isIntertwining τ ρ₀) ((φ.trans F).symm A) v
      ).trans (hdiff ρ₀ hρ hs₀)
  have hvD (i : Fin (r + 1)) : d (Q (.inr i) (.inr i)) v = (m i : ℂ) • v := by
    apply hj
    rw [hjD, hw, map_smul]
    rfl
  have hvR (i j' : T[r]) (hij : h j' < h i) : d (Q i j') v = 0 := by
    apply hj
    rw [hjD, hr i j' hij, map_zero]
  let τ' : Representation ℂ SO[T[r]] U :=
    τ.comp (typeASpecialOrthogonalCoordinateConjugation (.inr (Fin.last r) : T[r])).toMonoidHom
  obtain ⟨hτ', j', hI', hj', hjg, hvD', hvR'⟩ :=
    typeAEvenPairedHighestWeight_reflected_summand r hV hU ρ hs₀ τ hτ j hj φ hφ F hF m v hv hvD hvR
  let : IsIrreducible τ' := hI'
  have hne : ¬ Nonempty (τ.Equiv τ') := by
    rintro ⟨e⟩
    let d' := (complexifiedFiniteRepresentationLieHom hU τ' hτ').comp (φ.trans F).symm.toLieHom
    have hnat (A : L[r]) : e (d A v) = d' A (e v) :=
      complexifiedFiniteRepresentationDifferential_natural_of_intertwining
        hU hU τ' τ hτ' hτ e.toIntertwiningMap.toLinearMap
        (e.toIntertwiningMap.isIntertwining τ τ') ((φ.trans F).symm A) v
    have hE (i : Fin (r + 1)) : d' (Q (.inr i) (.inr i)) (e v) = (m i : ℂ) • e v := by
      rw [← hnat, hvD, map_smul]
    have hR (i j : T[r]) (hij : h j < h i) : d' (Q i j) (e v) = 0 := by
      rw [← hnat, hvR i j hij, map_zero]
    have hev : e v ≠ 0 := fun he ↦ hv (e.injective (he.trans (map_zero e).symm))
    have he := (typeAEvenPairedHighestWeights_agree r hU τ' hτ' (φ.trans F) (φ.trans F)
      Y hrot hrot (e v) v hev hv m (fun i ↦ if i = Fin.last r then -m i else m i)
      hE hvD' hR hvR').1
    have hz : m (Fin.last r) = -m (Fin.last r) := by
      simpa using congrFun he (Fin.last r)
    exact hm (by omega)
  have hmap : C'.toSubmodule = Submodule.map (ρ g) C.toSubmodule :=
    (typeAOrthogonalExteriorTensor_map_connectedOrbit k g x).symm
  have hmem (w : U) : j' w ∈ C'.toSubmodule := by
    rw [hmap]
    exact ⟨w.val, w.property, (hjg w).symm⟩
  let i : τ'.IntertwiningMap C'.toRepresentation :=
    ⟨j'.toLinearMap.codRestrict C'.toSubmodule hmem, fun t ↦ LinearMap.ext fun w ↦ Subtype.ext (by
      change j' (τ' t w) = compactExteriorTensorRepresentation k t (j' w)
      exact (j'.isIntertwining τ' ρ₀ t w).trans
        (congrArg (fun σ : Representation ℂ SO[T[r]] V[T[r],k] ↦ σ t (j' w)) hρ))⟩
  have hi : Function.Bijective i := by
    refine ⟨fun a b e ↦ hj' (congrArg (fun w : C'.toSubmodule ↦ w.val) e), fun w ↦ ?_⟩
    have hw' : w.val ∈ Submodule.map (ρ g) C.toSubmodule :=
      (congrArg (fun A : Submodule ℂ V[T[r],k] ↦ w.val ∈ A) hmap).mp w.property
    obtain ⟨u, hu, he⟩ := hw'
    exact ⟨⟨u, hu⟩, Subtype.ext ((hjg ⟨u, hu⟩).trans he)⟩
  let e := i.ofBijective hi
  have hI'' : IsIrreducible C'.toRepresentation := irreducible_of_exteriorOrbitEquiv e
  have hne' : ¬ Nonempty (C.toRepresentation.Equiv C'.toRepresentation) :=
    fun ⟨E⟩ ↦ hne ⟨E.trans e.symm⟩
  exact ⟨hI'', hne', isIrreducible_typeAOrthogonalExteriorOrbit_of_reflectedConnected (J := T[r])
    (.inr (Fin.last r)) k x hV hI hI'' hne'⟩

end Langlands.RealCoveringGroups
