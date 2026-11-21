import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExteriorPairing

/-! # Exterior orbit occurrences in the actual Grassmannian quotients -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b
local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A

local instance orbitQuotientTensorGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- An irreducible exterior orbit with nonzero pairing on the upper block
and absent from the lower block embeds into the actual quotient.

Blueprint: unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
-/
theorem exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient_of_pairing_ne_zero
    (b : J) (A A' : Finset J) (k : ℕ) (hA : A.card < k + 1)
    (hcard : 2 * (k + 1) ≤ Fintype.card J) (hV : Module.Finite ℂ V[k + 1])
    (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ) (hc : ∀ i, c i * c i = -1)
    (hpair : typeAExteriorBlockPairing A' (k + 1)
      (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c) ≠ 0)
    (e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation) (he : Function.Injective e) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit (k + 1) x
    Representation.IsIrreducible (k := ℂ) (G := K) (V := P.toSubmodule) P.toRepresentation →
    ∃ f : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e),
      Function.Injective f := by
  intro x P hI
  let := hI
  let := hV
  let Z := Z[A,b]
  let Y := Z[A',b]
  let : AddCommGroup (coindV (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K → ℂ) _
  let : AddCommGroup (coindV (B[A']).subtype (Representation.trivial ℂ (B[A']) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K → ℂ) _
  let : AddCommGroup Z.toSubmodule := Submodule.addCommGroup (R := ℂ) Z.toSubmodule
  let : AddCommGroup Y.toSubmodule := Submodule.addCommGroup (R := ℂ) Y.toSubmodule
  have hA' := exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_of_pairing_ne_zero b A' (k + 1) p c hpair
  obtain ⟨f, hf⟩ := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A' b P.toRepresentation).mpr hA'
  have ha : ¬ ∃ a : P.toRepresentation.IntertwiningMap Z.toRepresentation, Function.Injective a := by
    intro ha
    obtain ⟨a, ha₀, _⟩ := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A b P.toRepresentation).mp ha
    exact ha₀ (typeAOrthogonalExteriorOrbit_coind_eq_zero_of_smaller b A k hA hcard p c hc a)
  exact ⟨(subrepresentationQuotientMap (k := ℂ) (G := K) (V := Y.toSubmodule)
    (ρ := Y.toRepresentation) e.range).comp f,
    injective_quotient_range_comp_of_absent (k := ℂ) (G := K) (V := Z.toSubmodule) (W := Y.toSubmodule)
      (ρ := Z.toRepresentation) (σ := Y.toRepresentation) e he f hf ha⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- An irreducible exterior orbit split by the upper block and absent
from the lower block embeds into the actual quotient.

Blueprint: unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
-/
theorem exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient
    (b : J) (A A' : Finset J) (k : ℕ) (hA : A.card < k + 1)
    (hcard : 2 * (k + 1) ≤ Fintype.card J) (hV : Module.Finite ℂ V[k + 1])
    (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ) (hc : ∀ i, c i * c i = -1)
    (h₀ : ∀ i, p (i, false) ∈ A') (h₁ : ∀ i, p (i, true) ∉ A')
    (e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation) (he : Function.Injective e) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit (k + 1) x
    Representation.IsIrreducible (k := ℂ) (G := K) (V := P.toSubmodule) P.toRepresentation →
    ∃ f : P.toRepresentation.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e),
      Function.Injective f := by
  exact exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient_of_pairing_ne_zero
    b A A' k hA hcard hV p c hc
    (fun h ↦ one_ne_zero ((typeAExteriorBlockPairing_coordinatePairWedge A' p c h₀ h₁).symm.trans h)) e he

end Langlands.RealCoveringGroups
