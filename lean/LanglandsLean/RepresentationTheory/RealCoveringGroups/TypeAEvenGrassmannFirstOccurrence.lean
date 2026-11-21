import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannOrthogonalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeightNorm

/-! # First Grassmannian occurrence in even dimension -/

noncomputable section

open Matrix Representation LieAlgebra.Orthogonal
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
local notation "N[" J "]" => (GeneralLinearGroup.det.comp (K[J]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "Planes[" r "]" => (Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])

local instance evenGrassmannFirstOccurrenceRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5400000 in
/-- A smooth even orthogonal Grassmannian type with zero final coordinate
occurs in every degree containing its connected highest-weight support.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_occurrence_transfer
-/
theorem exists_typeAEvenGrassmannWeight_with_orthogonalOccurrence
    (r q : ℕ) (hq : q ≤ r + 1) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (τ : Representation ℂ SO[T[r]] W) [Representation.IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T[r]])) (hj : Function.Injective j) :
    let := typeAOrthogonalChartedSpace (.inr (Fin.last r) : T[r])
    let x : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let B (a : ℕ) (ha : a ≤ r + 1) := typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock x ha)
    let P (a : ℕ) (ha : a ≤ r + 1) := coind (B a ha).subtype (Representation.trivial ℂ (B a ha) ℂ)
    ∀ f : ρ.IntertwiningMap (P q hq), f ≠ 0 →
      let h := evenDecreasingPairHeight (r + 1)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      ∃ (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ) (e : Planes[r])
        (E : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r]) (v : W) (m : Fin (r + 1) → ℤ),
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ E (Z e i) = Q (.inr i) (.inr i)) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hW τ hτ
          (E.symm (Q (.inr i) (.inr i))) v = (m i : ℂ) • v) ∧
        (∀ i k, h k < h i → complexifiedFiniteRepresentationDifferential hW τ hτ (E.symm (Q i k)) v = 0) ∧
        (∀ i, Even (m i)) ∧ (∀ i k, i < k → |m k| ≤ m i) ∧
        (∀ i, q ≤ i.val → m i = 0) ∧
        ∀ (p : ℕ) (hp : p ≤ r + 1), (∀ i, p ≤ i.val → m i = 0) → m (Fin.last r) = 0 →
          ∃ g : ρ.IntertwiningMap (P p hp), Function.Injective g ∧
            ∀ y, ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (g y).val ∧ g y ∈ kFiniteVectors (P p hp) := by
  classical
  intro atlas x B P f hf h Q Z
  let := atlas
  let b : T[r] := .inr (Fin.last r)
  let A (a : ℕ) (ha : a ≤ r + 1) := typeAGrassmannCoordinateBlock x ha
  let H (a : ℕ) (ha : a ≤ r + 1) := (B a ha).comap ιₛ[T[r]]
  let D (a : ℕ) (ha : a ≤ r + 1) := coind (H a ha).subtype (Representation.trivial ℂ (H a ha) ℂ)
  obtain ⟨hτ, e, φ, F, _, _, he, v, m, hv, _, hvD, hvR, hm, hz, hdom, hfix, _⟩ :=
    exists_typeAEvenGrassmannRestriction_cases r q hq hV hW ρ hρ τ j hj f hf
  let E := φ.trans F
  have halign (e' : Planes[r]) (E' : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r])
      (w : W) (n : Fin (r + 1) → ℤ) (hw : w ≠ 0)
      (he' : ∀ i, e' i (.inl 0) = .inl i ∧ e' i (.inl 1) = .inr i ∧ E' (Z e' i) = Q (.inr i) (.inr i))
      (hwD : ∀ i, complexifiedFiniteRepresentationDifferential hW τ hτ
        (E'.symm (Q (.inr i) (.inr i))) w = (n i : ℂ) • w)
      (hwR : ∀ i k, h k < h i → complexifiedFiniteRepresentationDifferential hW τ hτ (E'.symm (Q i k)) w = 0) :
      m = n ∧ w ∈ ℂ ∙ v := by
    have hZ (i : Fin (r + 1)) : E' (Z e i) = Q (.inr i) (.inr i) := by
      have hgen := eq_grassmann_planeGenerator_of_endpoints (e i) (e' i)
        ((he i).1.trans (he' i).1.symm) ((he i).2.1.trans (he' i).2.1.symm)
      dsimp only [Z]
      rw [hgen]
      exact (he' i).2.2
    exact typeAEvenPairedHighestWeights_agree r hW τ hτ E E' (Z e)
      (fun i ↦ (he i).2.2) hZ v w hv hw m n hvD hwD hvR hwR
  have hj₀ : j ≠ 0 := fun h₀ ↦ hv (hj (by simp only [h₀, IntertwiningMap.coe_zero, Pi.zero_apply]))
  obtain ⟨f₀, hf₀, _⟩ := exists_typeASpecialOrthogonalGrassmannIntertwiner_of_restriction
    (A q hq) b ρ τ j hj₀ f hf
  obtain ⟨e₀, E₀, w₀, n₀, he₀, hw₀, hw₀D, hw₀R, _, _, _, hocc⟩ :=
    exists_typeAEvenGrassmannWeight_with_smallerOccurrence (r + 1) q hq hW τ hτ f₀ hf₀
  have hmn := (halign e₀ E₀ w₀ n₀ hw₀ he₀ hw₀D hw₀R).1
  refine ⟨hτ, e, E, v, m, he, hv, hvD, hvR, hm, hdom, hz, ?_⟩
  intro p hp hsmall hlast
  obtain ⟨hjs, hjv⟩ := hfix hlast
  obtain ⟨u₀, hu₀⟩ := hocc p hp (fun k hk ↦ hmn ▸ hsmall k hk)
  let u := (smoothLocallyFinitePartIntertwiningEquiv (D p hp) hW hτ) u₀
  have hu : Function.Injective u := Subtype.val_injective.comp hu₀
  have hu' : u ≠ 0 := fun h₀ ↦ hv (hu (by simp only [h₀, IntertwiningMap.coe_zero, Pi.zero_apply]))
  obtain ⟨e', φ', F', _, _, he', w, n, hw, hwD, hwR, _, _, _, _, hzero⟩ :=
    exists_typeAEvenGrassmannHighestWeight_with_matrix (r + 1) p hp hW τ hτ u hu'
  have hwv := (halign e' (φ'.trans F') w n hw he' hwD hwR).2
  obtain ⟨z, hzv⟩ := Submodule.mem_span_singleton.mp hwv
  let je := j.ofBijective ⟨hj, hjs⟩
  let u' := u.comp je.symm.toIntertwiningMap
  have heval (t : IntertwiningMap (ρ.comp ιₛ[T[r]]) (D p hp))
      (ht : (t (j v)).val 1 = 0) : t = 0 := by
    have htw : ((t.comp j) w).val 1 = 0 := by
      rw [← hzv, map_smul]
      change z • (t (j v)).val 1 = 0
      rw [ht, smul_zero]
    have htj := hzero (t.comp j) htw
    apply DFunLike.ext
    intro y
    obtain ⟨y, rfl⟩ := hjs y
    exact DFunLike.congr_fun htj y
  obtain ⟨g, ⟨hg, hRg⟩, _⟩ := existsUnique_typeAOrthogonalGrassmannIntertwiner_of_fixed_reflection
    (A p hp) b ρ (j v) hjv heval u' (hu.comp je.symm.injective)
  have hgprop (y : V) : ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (g y).val ∧ g y ∈ kFiniteVectors (P p hp) := by
    have hmem : u (je.symm y) ∈ smoothLocallyFinitePart Iₛ[T[r]] (D p hp) := (u₀ (je.symm y)).property
    rw [smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced] at hmem
    obtain ⟨g', hg', hsm, hfin⟩ := exists_typeAOrthogonalGrassmannCompactFiniteExtension
      (A p hp) b (u' y) hmem.1 hmem.2
    have heq := typeARestrictOrthogonalGrassmannFunctions_injective (A p hp) b (hg'.trans (hRg y).symm)
    exact heq ▸ ⟨hsm, hfin⟩
  exact ⟨g, hg, hgprop⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5400000 in
/-- At first occurrence an even orthogonal Grassmannian type has full
connected weight support. The exterior column minimizes its shifted norm.

Blueprint: unitary_shimura.type_a_even_grassmann_first_occurrence
-/
theorem exists_typeAEvenGrassmannHighestWeight_of_firstOccurrence
    (r q : ℕ) (hq : q ≤ r + 1) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (τ : Representation ℂ SO[T[r]] W) [Representation.IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T[r]])) (hj : Function.Injective j) :
    let := typeAOrthogonalChartedSpace (.inr (Fin.last r) : T[r])
    let x : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let B (a : ℕ) (ha : a ≤ r + 1) := typeAOrthogonalBlockSubgroup (typeAGrassmannCoordinateBlock x ha)
    let P (a : ℕ) (ha : a ≤ r + 1) := coind (B a ha).subtype (Representation.trivial ℂ (B a ha) ℂ)
    ∀ f : ρ.IntertwiningMap (P q hq), f ≠ 0 →
      (∀ (a : ℕ) (ha : a ≤ r + 1), a + 1 = q → ∀ g : ρ.IntertwiningMap (P a ha),
        (∀ w, ContMDiff Iₛ[T[r]] 𝓘(ℝ, ℂ) ∞ (g w).val ∧ g w ∈ kFiniteVectors (P a ha)) → g = 0) →
      let h := evenDecreasingPairHeight (r + 1)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      let c := typeAExteriorHighestWeight (l := r + 1) q false
      ∃ (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ) (e : Planes[r])
        (E : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r]) (v : W) (m : Fin (r + 1) → ℤ),
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ E (Z e i) = Q (.inr i) (.inr i)) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hW τ hτ
          (E.symm (Q (.inr i) (.inr i))) v = (m i : ℂ) • v) ∧
        (∀ i k, h k < h i → complexifiedFiniteRepresentationDifferential hW τ hτ (E.symm (Q i k)) v = 0) ∧
        (∀ i, Even (m i)) ∧ (∀ i k, i < k → |m k| ≤ m i) ∧ (∀ i, m i ≠ 0 ↔ i.val < q) ∧
        typeACompactWeightNorm false c ≤ typeACompactWeightNorm false m ∧
        (typeACompactWeightNorm false c = typeACompactWeightNorm false m ↔ ∀ i, |m i| = c i) := by
  classical
  intro atlas x B P f hf hnew h Q Z c
  obtain ⟨hτ, e, E, v, m, he, hv, hvD, hvR, hm, hdom, hz, hocc⟩ :=
    exists_typeAEvenGrassmannWeight_with_orthogonalOccurrence r q hq hV hW ρ hρ τ j hj f hf
  have hs (i : Fin (r + 1)) : m i ≠ 0 ↔ i.val < q := by
    refine ⟨fun hi ↦ lt_of_not_ge fun hz' ↦ hi (hz i hz'), ?_⟩
    intro hi hmi
    let p := q - 1
    have hpq : p + 1 = q := by dsimp [p]; omega
    have hp : p ≤ r + 1 := by omega
    have hip : i.val ≤ p := by omega
    have hsmall (k : Fin (r + 1)) (hk : p ≤ k.val) : m k = 0 := by
      rcases lt_or_eq_of_le (hip.trans hk) with hlt | heq
      · have hd := hdom i k hlt
        rw [hmi] at hd
        exact abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))
      · have hik : i = k := Fin.ext heq
        rwa [← hik]
    have hlast : m (Fin.last r) = 0 := hsmall _ (by change p ≤ r; omega)
    obtain ⟨g, hg, hgprop⟩ := hocc p hp hsmall hlast
    have hg₀ := hnew p hp hpq g hgprop
    apply hv
    apply hj
    apply hg
    rw [hg₀]
    rfl
  obtain ⟨hle, heq⟩ := typeACompactWeightNorm_exterior_le false m hm hdom (by simp) hs
  exact ⟨hτ, e, E, v, m, he, hv, hvD, hvR, hm, hdom, hs, hle, heq⟩

end Langlands.RealCoveringGroups
