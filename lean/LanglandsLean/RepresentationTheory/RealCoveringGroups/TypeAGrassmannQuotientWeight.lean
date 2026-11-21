import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeightNorm

/-! # The shifted weight norm on successive Grassmannian quotients -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "K[" U "]" => typeAGeneralLinearOrthogonalSubgroup U
local notation "SO[" U "]" => ↥(Matrix.specialOrthogonalGroup U ℝ)
local notation "Iₛ[" U "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so U ℝ)))
local notation "N[" U "]" => (GeneralLinearGroup.det.comp (K[U]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A
local notation "P[" A "]" => coind (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b
local notation "T₀[" r "]" => (Fin r ⊕ Fin r)
local notation "T₁[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))

local notation "𝔨[" U "]" => GroupLieAlgebra Iₛ[U] SO[U]
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "Planes[" r "]" =>
  (Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T₀[r + 1] - 2)) ≃ T₀[r + 1])

local instance grassmannQuotientWeightRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The even successive Grassmannian quotient satisfies the shifted norm bound
with equality at the prescribed exterior profile.

Blueprint: unitary_shimura.type_a_grassmann_quotient_weight
-/
theorem exists_typeAEvenGrassmannHighestWeight_of_successiveQuotient
    (r p : ℕ) (hp : p + 1 ≤ r + 1) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T₀[r + 1]] V) [Representation.IsIrreducible ρ]
    (τ : Representation ℂ SO[T₀[r + 1]] W) [Representation.IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T₀[r + 1]])) (hj : Function.Injective j) :
    let x : Fin (r + 1) ↪ T₀[r + 1] := ⟨Sum.inl, Sum.inl_injective⟩
    let b : T₀[r + 1] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock x ((Nat.le_succ p).trans hp)
    let A' := typeAGrassmannCoordinateBlock x hp
    ∀ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e →
      ∀ z : ρ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e), Function.Injective z →
      let h := evenDecreasingPairHeight (r + 1)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₀[r + 1]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      let c := typeAExteriorHighestWeight (l := r + 1) (p + 1) false
      ∃ (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r + 1]]) hW τ) (e : Planes[r])
        (E : (ℂ ⊗[ℝ] 𝔨[T₀[r + 1]]) ≃ₗ⁅ℂ⁆ L[r]) (v : W) (m : Fin (r + 1) → ℤ),
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ E (Z e i) = Q (.inr i) (.inr i)) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hW τ hτ
          (E.symm (Q (.inr i) (.inr i))) v = (m i : ℂ) • v) ∧
        (∀ i k, h k < h i → complexifiedFiniteRepresentationDifferential hW τ hτ (E.symm (Q i k)) v = 0) ∧
        (∀ i, Even (m i)) ∧ (∀ i k, i < k → |m k| ≤ m i) ∧ (∀ i, m i ≠ 0 ↔ i.val < (p + 1)) ∧
        typeACompactWeightNorm false c ≤ typeACompactWeightNorm false m ∧
        (typeACompactWeightNorm false c = typeACompactWeightNorm false m ↔ ∀ i, |m i| = c i) := by
  intro x b A A' e he z hz h Q Z c
  let := typeAOrthogonalChartedSpace b
  obtain ⟨⟨f, hf⟩, habs⟩ := (exists_injective_typeAEvenGrassmannSuccessiveQuotient_iff r p hp ρ e he).mp ⟨z, hz⟩
  obtain ⟨hV, hsm⟩ := finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions A' b ρ f hf
  have hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r + 1]]) hV (ρ.comp ιₛ[T₀[r + 1]]) :=
    hsm.comp (ιₛ[T₀[r + 1]]) (contMDiff_typeASpecialOrthogonal_inclusion b)
  obtain ⟨g, hg, _⟩ := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A' b ρ).mp ⟨f, hf⟩
  refine exists_typeAEvenGrassmannHighestWeight_of_firstOccurrence r (p + 1) hp hV hW ρ hρ τ j hj g hg ?_
  intro a ha heq y hy
  have ha' : a = p := by omega
  subst a
  by_contra hy₀
  exact habs ((exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A b ρ).mpr ⟨y, hy₀, hy⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The odd successive Grassmannian quotient satisfies the shifted norm bound
with equality at the prescribed exterior profile.

Blueprint: unitary_shimura.type_a_grassmann_quotient_weight
-/
theorem exists_typeAOddGrassmannHighestWeight_of_successiveQuotient
    (r p : ℕ) (hp : p + 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ K[T₁[r]] V) [Representation.IsIrreducible ρ] :
    let x : Fin (r) ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
    let b : T₁[r] := .inl ()
    let A := typeAGrassmannCoordinateBlock x ((Nat.le_succ p).trans hp)
    let A' := typeAGrassmannCoordinateBlock x hp
    ∀ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e →
      ∀ z : ρ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e), Function.Injective z →
      let op := orthogonalOddOpposite (ι := Fin r)
      let ho := orthogonalOddOpposite_involutive (ι := Fin r)
      let h : T₁[r] → ℝ := Sum.elim (fun _ ↦ 0)
        (Sum.elim (fun i : Fin r ↦ -((r : ℝ) - i.val)) (fun i : Fin r ↦ (r : ℝ) - i.val))
      let c := typeAExteriorHighestWeight (l := r) (p + 1) false
      ∃ (hV : Module.Finite ℂ V)
        (hs : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) hV (ρ.comp ιₛ[T₁[r]]))
        (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₁[r] - 2)) ≃ T₁[r])
        (φ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₛ[T₁[r]] SO[T₁[r]]) ≃ₗ⁅ℂ⁆
          skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))
        (v : V) (m : Fin r → ℤ),
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₁[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ[T₁[r]]) hs
          (φ.symm (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i)))) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ[T₁[r]]) hs
          (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0) ∧
        (∀ i, Even (m i) ∧ 0 ≤ m i) ∧
        (∀ i, m i ≠ 0 ↔ i.val < (p + 1)) ∧
        typeACompactWeightNorm true c ≤ typeACompactWeightNorm true m ∧
        (typeACompactWeightNorm true c = typeACompactWeightNorm true m ↔ m = c) := by
  intro x b A A' e he z hz op ho h c
  let := typeAOrthogonalChartedSpace b
  obtain ⟨⟨f, hf⟩, habs⟩ := (exists_injective_typeAOddGrassmannSuccessiveQuotient_iff r p hp ρ e he).mp ⟨z, hz⟩
  obtain ⟨hV, hsm⟩ := finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions A' b ρ f hf
  have hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) hV (ρ.comp ιₛ[T₁[r]]) :=
    hsm.comp (ιₛ[T₁[r]]) (contMDiff_typeASpecialOrthogonal_inclusion b)
  obtain ⟨g, hg, _⟩ := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A' b ρ).mp ⟨f, hf⟩
  refine ⟨hV, hρ, exists_typeAOddGrassmannHighestWeight_of_firstOccurrence r (p + 1) hp hV ρ hρ g hg ?_⟩
  intro a ha heq y hy
  have ha' : a = p := by omega
  subst a
  by_contra hy₀
  exact habs ((exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A b ρ).mpr ⟨y, hy₀, hy⟩)

end Langlands.RealCoveringGroups
