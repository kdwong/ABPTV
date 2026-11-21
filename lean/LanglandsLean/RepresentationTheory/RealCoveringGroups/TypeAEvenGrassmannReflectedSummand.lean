import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenPairedHighestWeightReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # The reflected connected summand of an even orthogonal type -/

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
local notation "N[" J "]" => (GeneralLinearGroup.det.comp (K[J]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))

/-- Conjugation by a coordinate reflection on the standard special
orthogonal group, transported from its determinant-kernel realization. -/
def typeASpecialOrthogonalCoordinateConjugation
    {J : Type*} [Fintype J] [DecidableEq J] (j : J) : MulAut SO[J] :=
  let e := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  e.trans ((MulAut.conjNormal (H := N[J]) (typeAOrthogonalReflection j)).trans e.symm)

theorem typeASpecialOrthogonalCoordinateConjugation_apply
    {J : Type*} [Fintype J] [DecidableEq J] (j : J) (s : SO[J]) :
    ιₛ[J] (typeASpecialOrthogonalCoordinateConjugation j s) =
      typeAOrthogonalReflection j * ιₛ[J] s * (typeAOrthogonalReflection j)⁻¹ := by
  let e := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  let g := typeAOrthogonalReflection j
  change (e (e.symm (MulAut.conjNormal g (e s))) : K[J]) = g * (e s : K[J]) * g⁻¹
  rw [e.apply_symm_apply, MulAut.conjNormal_apply]

theorem typeAOrthogonalReflection_mul_self
    {J : Type*} [Fintype J] [DecidableEq J] (j : J) :
    typeAOrthogonalReflection j * typeAOrthogonalReflection j = 1 := by
  let g := typeAOrthogonalReflection j
  have hg : g⁻¹ = g := Subtype.ext (Units.ext rfl)
  change g * g = 1
  simpa only [hg] using inv_mul_cancel g

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- Reflection of a connected summand gives the actual conjugated
connected action, with the last highest-weight coordinate negated.

Blueprint: unitary_shimura.type_a_even_reflected_connected_summand
-/
theorem typeAEvenPairedHighestWeight_reflected_summand
    (r : ℕ) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T[r]] V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (τ : Representation ℂ SO[T[r]] W) [IsIrreducible τ]
    (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ)
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T[r]])) (hj : Function.Injective j)
    (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
    (hφ : ∀ (z : ℂ) (X : 𝔨[T[r]]) (a b : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) a b =
      z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) a b : ℝ))
    (F : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[orthogonalEvenOpposite (ι := Fin (r + 1))])
    (hF : ∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
      orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ))
    (m : Fin (r + 1) → ℤ) (v : W) (hv : v ≠ 0) :
    let h : T[r] → ℝ := Sum.elim (fun i ↦ -((r + 1 : ℕ) - (i.val : ℝ)))
      (fun i ↦ (r + 1 : ℕ) - (i.val : ℝ))
    let d := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp (φ.trans F).symm.toLieHom
    let Q := orthogonalPairingRootVector (orthogonalEvenOpposite (ι := Fin (r + 1)))
      orthogonalEvenOpposite_involutive
    (∀ i, d (Q (.inr i) (.inr i)) v = (m i : ℂ) • v) →
    (∀ i j, h j < h i → d (Q i j) v = 0) →
    let a := Fin.last r
    let g := typeAOrthogonalReflection (.inr a : T[r])
    let τ' : Representation ℂ SO[T[r]] W :=
      τ.comp (typeASpecialOrthogonalCoordinateConjugation (.inr a : T[r])).toMonoidHom
    ∃ (hτ' : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ')
      (j' : τ'.IntertwiningMap (ρ.comp ιₛ[T[r]])),
      IsIrreducible τ' ∧ Function.Injective j' ∧ (∀ w, j' w = ρ g (j w)) ∧
      let d' := (complexifiedFiniteRepresentationLieHom hW τ' hτ').comp
        (φ.trans F).symm.toLieHom
      (∀ i, d' (Q (.inr i) (.inr i)) v = ((if i = a then -m i else m i : ℤ) : ℂ) • v) ∧
      (∀ i j, h j < h i → d' (Q i j) v = 0) := by
  intro h d Q hw hp a g τ'
  let θ := typeASpecialOrthogonalCoordinateConjugation (.inr a : T[r])
  let ρ₀ : Representation ℂ SO[T[r]] V := ρ.comp ιₛ[T[r]]
  have hθ (s : SO[T[r]]) : ιₛ[T[r]] (θ s) = g * ιₛ[T[r]] s * g⁻¹ :=
    typeASpecialOrthogonalCoordinateConjugation_apply _ s
  have hg : g * g = 1 := typeAOrthogonalReflection_mul_self _
  have hgi : g⁻¹ = g := Subtype.ext (Units.ext rfl)
  have hJ (s : SO[T[r]]) (w : W) : ρ g (j (τ' s w)) = ρ₀ s (ρ g (j w)) := by
    change ρ g (j (τ (θ s) w)) = ρ (ιₛ[T[r]] s) (ρ g (j w))
    have he := j.isIntertwining τ ρ₀ (θ s) w
    change j (τ (θ s) w) = ρ (ιₛ[T[r]] (θ s)) (j w) at he
    have hr : g * ιₛ[T[r]] (θ s) = ιₛ[T[r]] s * g := by
      rw [hθ, hgi, ← mul_assoc, ← mul_assoc, hg, one_mul]
    rw [he, ← Module.End.mul_apply, ← map_mul, hr, map_mul, Module.End.mul_apply]
  let j' : τ'.IntertwiningMap ρ₀ :=
    ⟨(ρ g).comp j.toLinearMap, fun s ↦ LinearMap.ext (hJ s)⟩
  have hgg (w : V) : ρ g (ρ g w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, hg, map_one]
    rfl
  have hj' : Function.Injective j' := by
    intro w₁ w₂ h'
    apply hj
    have he := congrArg (fun w ↦ ρ g w) h'
    change ρ g (ρ g (j w₁)) = ρ g (ρ g (j w₂)) at he
    rwa [hgg, hgg] at he
  have hτ' := isSmoothFiniteRepresentation_of_injective_intertwining hV hW ρ₀ τ'
    hρ j'.toLinearMap hj' (j'.isIntertwining τ' ρ₀)
  have hI : IsIrreducible τ' :=
    (irreducible_comp_surjective_iff θ.toMonoidHom θ.surjective τ).mpr inferInstance
  let D := (complexifiedFiniteRepresentationLieHom hV ρ₀ hρ).comp (φ.trans F).symm.toLieHom
  let d' := (complexifiedFiniteRepresentationLieHom hW τ' hτ').comp (φ.trans F).symm.toLieHom
  let op := orthogonalEvenOpposite (ι := Fin (r + 1))
  have hn (Z : L[op]) (w : W) : j (d Z w) = D Z (j w) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hV hW ρ₀ τ hρ hτ
      j.toLinearMap (j.isIntertwining τ ρ₀) ((φ.trans F).symm Z) w
  have hn' (Z : L[op]) (w : W) : j' (d' Z w) = D Z (j' w) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hV hW ρ₀ τ' hρ hτ'
      j'.toLinearMap (j'.isIntertwining τ' ρ₀) ((φ.trans F).symm Z) w
  have hv' : j v ≠ 0 := fun he ↦ hv (hj (he.trans (map_zero j).symm))
  have hwD (i : Fin (r + 1)) : D (Q (.inr i) (.inr i)) (j v) = (m i : ℂ) • j v := by
    rw [← hn, hw, map_smul]
  have hpD (i k : T[r]) (hik : h k < h i) : D (Q i k) (j v) = 0 := by
    rw [← hn, hp i k hik, map_zero]
  obtain ⟨_, hw', hp'⟩ := typeAEvenPairedHighestWeight_reflection r hV ρ hρ φ hφ F hF m (j v) hv' hwD hpD
  refine ⟨hτ', j', hI, hj', fun _ ↦ rfl, ?_, ?_⟩
  · intro i
    apply hj'
    rw [hn', map_smul]
    exact hw' i
  · intro i k hik
    apply hj'
    rw [hn', map_zero]
    exact hp' i k hik

end Langlands.RealCoveringGroups
