import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeightNorm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannOrthogonalTypes

/-! # First Grassmannian occurrence in odd dimension -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

attribute [local instance] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "T[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))
local notation "K[" T "]" => typeAGeneralLinearOrthogonalSubgroup T
local notation "SO[" T "]" => ↥(Matrix.specialOrthogonalGroup T ℝ)
local notation "Iₛ[" T "]" =>
  𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so T ℝ)))
local notation "ιₛ[" T "]" => ((GeneralLinearGroup.det.comp (K[T]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := T)))

local instance oddGrassmannFirstOccurrenceRegularity {T : Type*} [Fintype T] [DecidableEq T] :
    LieGroup Iₛ[T] (minSmoothness ℝ 3) SO[T] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- A smooth odd orthogonal Grassmannian type occurs in every degree
containing its connected highest-weight support.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_occurrence_transfer
-/
theorem exists_typeAOddGrassmannWeight_with_orthogonalOccurrence
    (r q : ℕ) (hq : q ≤ r) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K[T[r]] V) [IsIrreducible ρ]
    (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]])) :
    let := typeAOrthogonalChartedSpace (J := T[r]) (.inl ())
    let B (a : ℕ) (ha : a ≤ r) :=
      typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock
        (⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩ :
          Fin r ↪ T[r]) ha)
    let C (a : ℕ) (ha : a ≤ r) := coind (B a ha).subtype (Representation.trivial ℂ (B a ha) ℂ)
    ∀ f : ρ.IntertwiningMap (C q hq), f ≠ 0 →
      let op := orthogonalOddOpposite (ι := Fin r)
      let ho := orthogonalOddOpposite_involutive (ι := Fin r)
      let h : T[r] → ℝ := Sum.elim (fun _ ↦ 0)
        (Sum.elim (fun i : Fin r ↦ -((r : ℝ) - i.val)) (fun i : Fin r ↦ (r : ℝ) - i.val))
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
        (φ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₛ[T[r]] SO[T[r]]) ≃ₗ⁅ℂ⁆
          skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))
        (v : V) (m : Fin r → ℤ),
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ[T[r]]) hs
          (φ.symm (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i)))) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ[T[r]]) hs
          (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0) ∧
        (∀ i, Even (m i) ∧ 0 ≤ m i) ∧ (∀ i k, i < k → |m k| ≤ m i) ∧
        (∀ i, q ≤ i.val → m i = 0) ∧
        ∀ (p : ℕ) (hp : p ≤ r), (∀ i, p ≤ i.val → m i = 0) →
          ∃ g : ρ.IntertwiningMap (C p hp), Function.Injective g ∧
            ∀ y, ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (g y).val ∧ g y ∈ kFiniteVectors (C p hp) := by
  classical
  intro atlas B C f hf op ho h
  let := atlas
  let j : T[r] := .inl ()
  let x : Fin r ↪ T[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩
  let A (a : ℕ) (ha : a ≤ r) := typeAGrassmannCoordinateBlock x ha
  let H (a : ℕ) (ha : a ≤ r) := (B a ha).comap ιₛ[T[r]]
  let D (a : ℕ) (ha : a ≤ r) := coind (H a ha).subtype (Representation.trivial ℂ (H a ha) ℂ)
  have hodd : Odd (Fintype.card T[r]) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    exact ⟨r, by omega⟩
  let τ : Representation ℂ SO[T[r]] V := ρ.comp ιₛ[T[r]]
  let : IsIrreducible τ := isIrreducible_typeAOddGrassmannRestriction (A q hq) j hodd ρ f hf
  let fK : τ.IntertwiningMap ((C q hq).comp ιₛ[T[r]]) :=
    ⟨f.toLinearMap, fun s ↦ f.isIntertwining' (ιₛ[T[r]] s)⟩
  let R := typeARestrictOrthogonalGrassmannFunctions (A q hq)
  let fS := R.comp fK
  have hfS : fS ≠ 0 := by
    intro hn
    apply hf
    apply DFunLike.ext
    intro v
    apply typeARestrictOrthogonalGrassmannFunctions_injective (A q hq) j
    change fS v = R 0
    simp only [hn, IntertwiningMap.coe_zero, Pi.zero_apply, map_zero]
  obtain ⟨e, φ, v, m, hφ, hv, hw, hp, hm, hz, hd, hn, hocc⟩ :=
    exists_typeAOddGrassmannWeight_with_smallerOccurrence r q hq hV τ hs fS hfS
  refine ⟨e, φ, v, m, hφ, hv, hw, hp, fun i ↦ ⟨hm i, hn i⟩, hd, hz, ?_⟩
  intro p hp' hsmall
  obtain ⟨u₀, hu₀⟩ := hocc p hp' hsmall
  let u := (smoothLocallyFinitePartIntertwiningEquiv (D p hp') hV hs) u₀
  have hu : Function.Injective u := Subtype.val_injective.comp hu₀
  obtain ⟨g, ⟨hg, hRg⟩, _⟩ := existsUnique_typeAOddGrassmannIntertwiner_of_specialOrthogonal
    (A q hq) (A p hp') j hodd ρ f hf u hu
  let l : V →ₗ[ℂ] ℂ := (LinearMap.proj (1 : SO[T[r]])).comp
    ((coindV (H p hp').subtype (Representation.trivial ℂ (H p hp') ℂ)).subtype.comp u.toLinearMap)
  have hval (w : V) : (u w).val = fun s ↦ l (τ s w) := by
    funext s
    have he := congrArg (fun z ↦ z.val (1 : SO[T[r]])) (u.isIntertwining τ (D p hp') s w)
    change l (τ s w) = (u w).val (1 * s) at he
    simpa only [one_mul] using he.symm
  have hsmooth (w : V) : ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (u w).val := by
    rw [hval w]
    exact contMDiff_linearMap_finite_orbit hV τ hs l w
  have hfin (w : V) : u w ∈ kFiniteVectors (D p hp') :=
    ⟨u.range, ⟨w, rfl⟩, by let := hV; exact Module.Finite.range u.toLinearMap⟩
  have hgprop (w : V) : ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (g w).val ∧
      g w ∈ kFiniteVectors (C p hp') := by
    obtain ⟨y, hy, hsm, hfn⟩ := exists_typeAOrthogonalGrassmannCompactFiniteExtension
      (A p hp') j (u w) (hsmooth w) (hfin w)
    have he := typeARestrictOrthogonalGrassmannFunctions_injective (A p hp') j
      (hy.trans (hRg w).symm)
    exact he ▸ ⟨hsm, hfn⟩
  exact ⟨g, hg, hgprop⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- The highest weight of a new odd-dimensional orthogonal Grassmannian
type has full support, and the exterior weight minimizes its shifted norm.

Blueprint: unitary_shimura.type_a_odd_grassmann_first_occurrence
-/
theorem exists_typeAOddGrassmannHighestWeight_of_firstOccurrence
    (r q : ℕ) (hq : q ≤ r) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K[T[r]] V) [IsIrreducible ρ]
    (hs : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]])) :
    let := typeAOrthogonalChartedSpace (J := T[r]) (.inl ())
    let B (a : ℕ) (ha : a ≤ r) :=
      typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock
        (⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩ :
          Fin r ↪ T[r]) ha)
    let C (a : ℕ) (ha : a ≤ r) := coind (B a ha).subtype (Representation.trivial ℂ (B a ha) ℂ)
    ∀ f : ρ.IntertwiningMap (C q hq), f ≠ 0 →
      (∀ (a : ℕ) (ha : a ≤ r), a + 1 = q → ∀ g : ρ.IntertwiningMap (C a ha),
        (∀ w, ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (g w).val ∧ g w ∈ kFiniteVectors (C a ha)) → g = 0) →
      let op := orthogonalOddOpposite (ι := Fin r)
      let ho := orthogonalOddOpposite_involutive (ι := Fin r)
      let h : T[r] → ℝ := Sum.elim (fun _ ↦ 0)
        (Sum.elim (fun i : Fin r ↦ -((r : ℝ) - i.val)) (fun i : Fin r ↦ (r : ℝ) - i.val))
      let c := typeAExteriorHighestWeight (l := r) q false
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
        (φ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₛ[T[r]] SO[T[r]]) ≃ₗ⁅ℂ⁆
          skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op))
        (v : V) (m : Fin r → ℤ),
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ[T[r]]) hs
          (φ.symm (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i)))) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hV (ρ.comp ιₛ[T[r]]) hs
          (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0) ∧
        (∀ i, Even (m i) ∧ 0 ≤ m i) ∧
        (∀ i, m i ≠ 0 ↔ i.val < q) ∧
        typeACompactWeightNorm true c ≤ typeACompactWeightNorm true m ∧
        (typeACompactWeightNorm true c = typeACompactWeightNorm true m ↔ m = c) := by
  classical
  intro atlas B C f hf hnew op ho h c
  obtain ⟨e, φ, v, m, hφ, hv, hw, hp, hm, hd, hz, hocc⟩ :=
    exists_typeAOddGrassmannWeight_with_orthogonalOccurrence r q hq hV ρ hs f hf
  have hn (i : Fin r) : 0 ≤ m i := (hm i).2
  have hsupport (i : Fin r) : m i ≠ 0 ↔ i.val < q := by
    refine ⟨fun hi ↦ lt_of_not_ge fun hq' ↦ hi (hz i hq'), ?_⟩
    intro hi hmi
    let p := q - 1
    have hpq : p + 1 = q := by dsimp [p]; omega
    have hpr : p ≤ r := by omega
    have hip : i.val ≤ p := by dsimp [p]; omega
    have hsmall (k : Fin r) (hk : p ≤ k.val) : m k = 0 := by
      rcases lt_or_eq_of_le (hip.trans hk) with hlt | heq
      · have hd' := hd i k hlt
        rw [hmi] at hd'
        exact abs_eq_zero.mp (le_antisymm hd' (abs_nonneg _))
      · have hik : i = k := Fin.ext heq
        rwa [← hik]
    obtain ⟨g, hg, hgprop⟩ := hocc p hpr hsmall
    have hg₀ := hnew p hpr hpq g hgprop
    have hV0 : ∀ w : V, w = 0 := by
      intro w
      apply hg
      rw [hg₀]
      rfl
    exact hv (hV0 v)
  obtain ⟨hle, heq⟩ := typeACompactWeightNorm_exterior_le true m (fun i ↦ (hm i).1) hd (fun _ ↦ hn) hsupport
  refine ⟨e, φ, v, m, hφ, hv, hw, hp, hm, hsupport, hle, ?_⟩
  rw [heq]
  have habs (i : Fin r) : |m i| = m i := abs_of_nonneg (hn i)
  simp_rw [habs]
  exact ⟨fun h' ↦ funext h', fun h' i ↦ congrFun h' i⟩

end Langlands.RealCoveringGroups
