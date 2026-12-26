import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeCoverCenter

/-!
# The image of the associated Cartan map

The home entry is `unitary_shimura.associated_linear_group`. The image of the
lattice map on classes modulo two is the radical of the normalized coroot
form. The identification with the image of the center uses the covering
commutator formula as an explicit hypothesis.

## Conversions

`Multiplicative` writes the additive quotient of a lattice multiplicatively.
`Additive` writes the real multiplicative group additively for the tensor
product over the integers.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open LinearMap (BilinForm)
open scoped Pointwise TensorProduct commutatorElement

variable {L K : Type*} [AddCommGroup L] [AddCommGroup K]

section RootSystem

variable {ι X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  (P : RootPairing ι ℚ X Y) [Fintype ι] [P.IsRootSystem]

/-- The normalized form on the coroot space is characterized by
`B(Γ λ, y) = ⟨λ,y⟩`.

Blueprint: unitary_shimura.normalized_coroot_form
-/
def normalizedCorootForm (long : ι) : BilinForm ℚ Y :=
  P.toLinearMap.comp (normalizedWeightToCoweight P long).symm.toLinearMap

@[simp] theorem normalizedCorootForm_weightToCoweight (long : ι) (x : X) (y : Y) :
    normalizedCorootForm P long (normalizedWeightToCoweight P long x) y = P.toLinearMap x y := by
  simp [normalizedCorootForm]

theorem normalizedCorootForm_isSymm (long : ι) : (normalizedCorootForm P long).IsSymm := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := (normalizedWeightToCoweight P long).surjective x
  obtain ⟨b, rfl⟩ := (normalizedWeightToCoweight P long).surjective y
  simpa only [normalizedCorootForm_weightToCoweight] using
    pairing_normalizedWeightToCoweight_symm P long a b

private theorem mem_range_int_of_two_dvd {n : ℤ} :
    (n : ℚ) / 2 ∈ (Algebra.linearMap ℤ ℚ).range ↔ (2 : ℤ) ∣ n := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h : (k : ℚ) = (n : ℚ) / 2 := hk
    exact_mod_cast (show (n : ℚ) = 2 * (k : ℚ) by linarith)
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; change (k : ℚ) = 2 * (k : ℚ) / 2; ring⟩

omit [Fintype ι] [P.IsRootSystem] in
private theorem int_pairing_range_iff (f : Y →ₗ[ℚ] ℚ) :
    (∀ y : P.corootSpan ℤ, f y ∈ (Algebra.linearMap ℤ ℚ).range) ↔
      ∀ i, f (P.coroot i) ∈ (Algebra.linearMap ℤ ℚ).range := by
  refine ⟨fun h i ↦ h (P.corootSpanMem ℤ i), fun h y ↦ ?_⟩
  have hle : P.corootSpan ℤ ≤ (Algebra.linearMap ℤ ℚ).range.comap (f.restrictScalars ℤ) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hle y.property

private theorem normalizedCorootForm_apply_coroot (long : ι) (t : ι → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1) (i : ι) (y : Y) :
    normalizedCorootForm P long (P.coroot i) y = (t i : ℚ) * P.toLinearMap (P.root i) y := by
  have h : normalizedWeightToCoweight P long ((t i : ℚ) • P.root i) = P.coroot i := by
    rw [map_smul, normalizedWeightToCoweight_root, smul_smul, ht, one_smul]
  rw [← h, normalizedCorootForm_weightToCoweight, map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem normalizedCorootForm_mem_int [P.IsCrystallographic] (long : ι)
    (t : ι → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    (x y : P.corootSpan ℤ) :
    normalizedCorootForm P long x y ∈ (Algebra.linearMap ℤ ℚ).range := by
  rw [(normalizedCorootForm_isSymm P long).eq]
  apply (int_pairing_range_iff P (normalizedCorootForm P long y)).mpr _ x
  intro i
  rw [(normalizedCorootForm_isSymm P long).eq, normalizedCorootForm_apply_coroot P long t ht]
  refine ⟨t i * P.root'In ℤ i y, ?_⟩
  change ((t i * P.root'In ℤ i y : ℤ) : ℚ) = _
  rw [Int.cast_mul]
  exact congrArg ((t i : ℚ) * ·) (P.algebraMap_root'In_apply ℤ i y)

/-- The integral normalized coroot form is the restriction of the rational
form to the coroot lattice. The integers `t` are the reciprocals of the
relative squared root lengths.

Blueprint: unitary_shimura.normalized_coroot_form
-/
def integralNormalizedCorootForm [P.IsCrystallographic] (long : ι)
    (t : ι → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1) :
    BilinForm ℤ (P.corootSpan ℤ) :=
  LinearMap.restrictScalarsRange₂ (P.corootSpan ℤ).subtype (P.corootSpan ℤ).subtype
    (Algebra.linearMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (normalizedCorootForm P long) (normalizedCorootForm_mem_int P long t ht)

@[simp] theorem cast_integralNormalizedCorootForm [P.IsCrystallographic] (long : ι)
    (t : ι → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    (x y : P.corootSpan ℤ) :
    (integralNormalizedCorootForm P long t ht x y : ℚ) = normalizedCorootForm P long x y :=
  LinearMap.restrictScalarsRange₂_apply (P.corootSpan ℤ).subtype (P.corootSpan ℤ).subtype
    (Algebra.linearMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (normalizedCorootForm P long) (normalizedCorootForm_mem_int P long t ht) x y

private theorem half_form_apply (long : ι)
    (B : BilinForm ℤ (P.corootSpan ℤ))
    (hB : ∀ x y : P.corootSpan ℤ, (B x y : ℚ) = normalizedCorootForm P long x y)
    (x y : P.corootSpan ℤ) :
    normalizedCorootForm P long ((2 : ℚ)⁻¹ • (x : Y)) y = (B x y : ℚ) / 2 := by
  rw [hB, map_smul, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- In the dual case, the lattice map has image precisely the coroots whose
pairings against the entire coroot lattice are even.

Blueprint: unitary_shimura.normalized_coroot_form
-/
theorem mem_range_associatedDualLatticeMap_iff (long : ι)
    (B : BilinForm ℤ (P.corootSpan ℤ))
    (hB : ∀ x y : P.corootSpan ℤ, (B x y : ℚ) = normalizedCorootForm P long x y)
    (x : P.corootSpan ℤ) :
    x ∈ (associatedLatticeMap P.flip
      (associatedDualScaling P long : X →ₗ[ℚ] Y) (P.corootSpan ℤ)).range ↔
      ∀ y, (2 : ℤ) ∣ B x y := by
  let weight := (normalizedWeightToCoweight P long).symm ((2 : ℚ)⁻¹ • (x : Y))
  have hweight : associatedDualScaling P long weight = x := by
    simp [weight, smul_smul]
  have heval (y : P.corootSpan ℤ) : P.toLinearMap weight y = (B x y : ℚ) / 2 := by
    rw [← normalizedCorootForm_weightToCoweight P long weight]
    simpa only [weight, LinearEquiv.apply_symm_apply] using half_form_apply P long B hB x y
  have hmem : weight ∈ integralCoweightLattice P.flip ↔ ∀ y, (2 : ℤ) ∣ B x y := by
    rw [mem_integralCoweightLattice_iff]
    change (∀ i, P.toLinearMap weight (P.coroot i) ∈ (Algebra.linearMap ℤ ℚ).range) ↔ _
    rw [← int_pairing_range_iff P (P.toLinearMap weight)]
    simp only [heval, mem_range_int_of_two_dvd]
  constructor
  · rintro ⟨v, hv⟩
    apply hmem.mp
    have he : (v : X) = weight := (associatedDualScaling P long).injective
      ((congrArg Subtype.val hv).trans hweight.symm)
    exact he ▸ v.property.1
  · intro h
    refine ⟨⟨weight, hmem.mpr h, ?_⟩, Subtype.ext hweight⟩
    change associatedDualScaling P long weight ∈ P.corootSpan ℤ
    rw [hweight]
    exact x.property

/-- In the simply laced and type `G₂` cases, the root length reciprocals
are odd. The same-system lattice map then has image precisely the coroots
whose pairings against the entire coroot lattice are even.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem mem_range_associatedLatticeMap_iff [P.IsCrystallographic] (long : ι)
    (t : ι → ℤ) (ht : ∀ i, ¬ (2 : ℤ) ∣ t i)
    (hΓ : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    (B : BilinForm ℤ (P.corootSpan ℤ))
    (hB : ∀ x y : P.corootSpan ℤ, (B x y : ℚ) = normalizedCorootForm P long x y)
    (x : P.corootSpan ℤ) :
    x ∈ (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
      (P.corootSpan ℤ)).range ↔ ∀ y, (2 : ℤ) ∣ B x y := by
  let v := (2 : ℚ)⁻¹ • (x : Y)
  have hv : (associatedScaling : Y ≃ₗ[ℚ] Y) v = x := by
    simp [v, smul_smul]
  have hpair (i : ι) :
      B x (P.corootSpanMem ℤ i) = t i * P.root'In ℤ i x := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, hB, (normalizedCorootForm_isSymm P long).eq]
    change normalizedCorootForm P long (P.coroot i) (x : Y) = _
    rw [normalizedCorootForm_apply_coroot P long t hΓ]
    congr 1
    exact (P.algebraMap_root'In_apply ℤ i x).symm
  have hmem : v ∈ integralCoweightLattice P ↔ ∀ y, (2 : ℤ) ∣ B x y := by
    rw [mem_integralCoweightLattice_iff]
    have hright : (∀ y, (2 : ℤ) ∣ B x y) ↔
        ∀ i, (2 : ℤ) ∣ B x (P.corootSpanMem ℤ i) := by
      simp only [← mem_range_int_of_two_dvd, ← half_form_apply P long B hB x]
      exact int_pairing_range_iff P (normalizedCorootForm P long v)
    rw [hright]
    apply forall_congr'
    intro i
    have hcast : P.toLinearMap (P.root i) v = (P.root'In ℤ i x : ℚ) / 2 := by
      change P.root' i ((2 : ℚ)⁻¹ • (x : Y)) = _
      rw [map_smul, smul_eq_mul, ← P.algebraMap_root'In_apply ℤ i x, div_eq_inv_mul]
      rfl
    rw [hcast, mem_range_int_of_two_dvd, hpair, Int.prime_two.dvd_mul, or_iff_right (ht i)]
  constructor
  · rintro ⟨u, hu⟩
    apply hmem.mp
    have he : (u : Y) = v := (associatedScaling : Y ≃ₗ[ℚ] Y).injective
      ((congrArg Subtype.val hu).trans hv.symm)
    exact he ▸ u.property.1
  · intro h
    refine ⟨⟨v, hmem.mpr h, ?_⟩, Subtype.ext hv⟩
    change (associatedScaling : Y ≃ₗ[ℚ] Y) v ∈ P.corootSpan ℤ
    rw [hv]
    exact x.property

end RootSystem

end Langlands.RealCoveringGroups
