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

/-- The homomorphism on compact parts is the lattice homomorphism modulo two.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedCompactCartanMap (ψ : L →ₗ[ℤ] K) :
    (L ⧸ (2 : ℤ) • (⊤ : Submodule ℤ L)) →ₗ[ℤ]
      K ⧸ (2 : ℤ) • (⊤ : Submodule ℤ K) :=
  Submodule.mapQ _ _ ψ <| by
    intro x hx
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (2 : ℤ) ⊤).mp hx
    change ψ ((2 : ℤ) • y) ∈ (2 : ℤ) • (⊤ : Submodule ℤ K)
    rw [map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- The map on the split real tori is induced from the lattice map by
tensoring with the group of nonzero real numbers.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedRealCartanMap (ψ : L →ₗ[ℤ] K) :
    Multiplicative (Additive ℝˣ ⊗[ℤ] L) →* Multiplicative (Additive ℝˣ ⊗[ℤ] K) :=
  (TensorProduct.map (LinearMap.id : Additive ℝˣ →ₗ[ℤ] Additive ℝˣ) ψ).toAddMonoidHom.toMultiplicative

@[simp] theorem associatedRealCartanMap_tmul (ψ : L →ₗ[ℤ] K) (u : ℝˣ) (x : L) :
    associatedRealCartanMap ψ (Multiplicative.ofAdd (Additive.ofMul u ⊗ₜ[ℤ] x)) =
      Multiplicative.ofAdd (Additive.ofMul u ⊗ₜ[ℤ] ψ x) := by
  change TensorProduct.map (LinearMap.id : Additive ℝˣ →ₗ[ℤ] Additive ℝˣ) ψ
    (Additive.ofMul u ⊗ₜ[ℤ] x) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

private theorem range_associatedCompactCartanMap_eq_radical (ψ : L →ₗ[ℤ] K)
    (B : BilinForm ℤ K) (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y) :
    (associatedCompactCartanMap ψ).range =
      (modTwoBilinForm B).ker.restrictScalars ℤ := by
  ext q
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ l
    change Submodule.Quotient.mk (ψ v) ∈ (modTwoBilinForm B).ker
    exact (mk_mem_modTwoBilinForm_ker B (ψ v)).mpr ((hψ _).mp ⟨v, rfl⟩)
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    intro hx
    obtain ⟨v, hv⟩ := (hψ x).mpr ((mk_mem_modTwoBilinForm_ker B x).mp hx)
    exact ⟨Submodule.Quotient.mk v, congrArg Submodule.Quotient.mk hv⟩

/-- The image on compact parts is the image of the center of the double
cover whenever the lattice image is the even-pairing sublattice and the
commutator is given by the integral form.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem range_associatedCompactCartanMap_eq_map_center {E : Type*} [Group E]
    (ψ : L →ₗ[ℤ] K) (B : BilinForm ℤ K)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (C : RealCoveringGroup.AlgebraicDoubleCover
      (Multiplicative (K ⧸ (2 : ℤ) • (⊤ : Submodule ℤ K))) E)
    (hcomm : ∀ (x y : K) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ B x y) :
    (associatedCompactCartanMap ψ).toAddMonoidHom.toMultiplicative.range =
      (Subgroup.center E).map C.proj := by
  rw [map_center_eq_modTwoBilinForm_ker B C hcomm]
  have hr := range_associatedCompactCartanMap_eq_radical ψ B hψ
  ext q
  exact SetLike.ext_iff.mp hr q.toAdd

/-- In the positive and compact factorization of the split real Cartans, a
surjection on positive factors and the prescribed map on compact factors
have image equal to the projection of the center. The commutator formula is
stated on the original lifts in the cover of the product.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem range_prod_associatedCompactCartanMap_eq_map_center
    {A A' E : Type*} [CommGroup A] [CommGroup A'] [Group E]
    (f : A' →* A) (hf : Function.Surjective f)
    (ψ : L →ₗ[ℤ] K) (B : BilinForm ℤ K)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (C : RealCoveringGroup.AlgebraicDoubleCover
      (A × Multiplicative (K ⧸ (2 : ℤ) • (⊤ : Submodule ℤ K))) E)
    (hcomm : ∀ (u v : A) (x y : K) (a b : E),
      C.proj a = (u, Multiplicative.ofAdd (Submodule.Quotient.mk x)) →
      C.proj b = (v, Multiplicative.ofAdd (Submodule.Quotient.mk y)) →
      ⁅a, b⁆ = C.z ^ B x y) :
    (f.prodMap (associatedCompactCartanMap ψ).toAddMonoidHom.toMultiplicative).range =
      (Subgroup.center E).map C.proj := by
  let g := (associatedCompactCartanMap ψ).toAddMonoidHom.toMultiplicative
  have hz : orderOf C.z = 2 :=
    orderOf_eq_prime (by simpa only [pow_two] using C.z_mul_z) C.z_ne_one
  rw [map_center_eq_commutatorRadical]
  ext ⟨u, q⟩
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q.toAdd
  have hq : Multiplicative.ofAdd (Submodule.Quotient.mk x) = q :=
    congrArg Multiplicative.ofAdd hx
  subst q
  have hprod : (u, Multiplicative.ofAdd (Submodule.Quotient.mk x)) ∈ (f.prodMap g).range ↔
      Multiplicative.ofAdd (Submodule.Quotient.mk x) ∈ g.range := by
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩
      exact ⟨b, congrArg Prod.snd hab⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := hf u
      exact ⟨(a, b), Prod.ext ha hb⟩
  change (u, Multiplicative.ofAdd (Submodule.Quotient.mk x)) ∈ (f.prodMap g).range ↔ _
  rw [hprod, mem_commutatorRadical]
  change Submodule.Quotient.mk x ∈ (associatedCompactCartanMap ψ).range ↔ _
  rw [range_associatedCompactCartanMap_eq_radical ψ B hψ]
  change Submodule.Quotient.mk x ∈ (modTwoBilinForm B).ker ↔ _
  rw [mk_mem_modTwoBilinForm_ker]
  obtain ⟨a, ha⟩ := C.surjective (u, Multiplicative.ofAdd (Submodule.Quotient.mk x))
  have hp (v : A) (y : K) :
      commutatorPairing C (u, Multiplicative.ofAdd (Submodule.Quotient.mk x))
        (v, Multiplicative.ofAdd (Submodule.Quotient.mk y)) = 1 ↔ (2 : ℤ) ∣ B x y := by
    obtain ⟨b, hb⟩ := C.surjective (v, Multiplicative.ofAdd (Submodule.Quotient.mk y))
    rw [← Subtype.coe_inj, Subgroup.coe_one, ← ha, ← hb, commutatorPairing_apply_proj,
      hcomm u v x y a b ha hb, ← orderOf_dvd_iff_zpow_eq_one, hz]
    rfl
  constructor
  · intro h p
    obtain ⟨v, q⟩ := p
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ q.toAdd
    rw [← show Multiplicative.ofAdd (Submodule.Quotient.mk y) = q from
      congrArg Multiplicative.ofAdd hy]
    exact (hp v y).mpr (h y)
  · intro h y
    exact (hp 1 y).mp (h (1, Multiplicative.ofAdd (Submodule.Quotient.mk y)))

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

/-- Pairing a lattice element with a coroot in the normalized integral form
is evaluation of the corresponding root times its reciprocal length factor. -/
theorem integralNormalizedCorootForm_apply_coroot_right [P.IsCrystallographic]
    (long : ι) (t : ι → ℤ) (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    (x : P.corootSpan ℤ) (i : ι) :
    integralNormalizedCorootForm P long t ht x (P.corootSpanMem ℤ i) =
      t i * P.root'In ℤ i x := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, cast_integralNormalizedCorootForm, (normalizedCorootForm_isSymm P long).eq]
  change normalizedCorootForm P long (P.coroot i) (x : Y) = _
  rw [normalizedCorootForm_apply_coroot P long t ht]
  congr 1
  exact (P.algebraMap_root'In_apply ℤ i x).symm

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

/-- The map on the compact part is trivial for the unchanged system of
type `G₂`. The coweight and coroot lattices agree in this case.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedCompactCartanMap_eq_zero_of_isG2 [P.IsG2] :
    associatedCompactCartanMap
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ)) = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx : (x : Y) ∈ P.corootSpan ℤ :=
    le_of_eq (integralCoweightLattice_eq_corootSpan_of_isG2 P) x.property.1
  change Submodule.Quotient.mk (associatedLatticeMap P
    (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap (P.corootSpan ℤ) x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨x, hx⟩, Submodule.mem_top, ?_⟩
  apply Subtype.ext
  change (2 : ℤ) • (x : Y) = (2 : ℚ) • (x : Y)
  rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat]

end RootSystem

end Langlands.RealCoveringGroups
