import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.G2
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The associated root datum

The home entry is `unitary_shimura.associated_linear_group`. In the simply laced
and type `G₂` cases the rational root system is unchanged. In the other cases
it is replaced by its dual. In each case the cocharacter lattice is the
intersection of the coweight lattice with the inverse image of the original
coroot lattice under the prescribed rational map.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Module
open scoped TensorProduct

variable {ι X Y Z : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup Z] [Module ℚ Z]

/-- The coweight lattice consists of the vectors pairing integrally with every root.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def integralCoweightLattice (P : RootPairing ι ℚ X Y) : Submodule ℤ Y :=
  ⨅ i, (Algebra.linearMap ℤ ℚ).range.comap ((P.root' i).restrictScalars ℤ)

theorem mem_integralCoweightLattice_iff (P : RootPairing ι ℚ X Y) (y : Y) :
    y ∈ integralCoweightLattice P ↔
      ∀ i, P.toLinearMap (P.root i) y ∈ (Algebra.linearMap ℤ ℚ).range := by
  simp [integralCoweightLattice, RootPairing.root']

theorem corootSpan_le_integralCoweightLattice (P : RootPairing ι ℚ X Y)
    [P.IsCrystallographic] :
    P.corootSpan ℤ ≤ integralCoweightLattice P := by
  intro y hy
  exact (mem_integralCoweightLattice_iff P y).mpr
    fun i ↦ P.root'_apply_apply_mem_of_mem_span ℤ hy i

/-- The cocharacter lattice of the associated group consists of coweights of
the prescribed rational root system whose images under the prescribed map are
in the original coroot lattice.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedCocharacterLattice (P : RootPairing ι ℚ X Y) (ψ : Y →ₗ[ℚ] Z)
    (K : Submodule ℤ Z) : Submodule ℤ Y :=
  integralCoweightLattice P ⊓ K.comap (ψ.restrictScalars ℤ)

/-- The homomorphism `Ψ` on cocharacter lattices is the restriction of the
prescribed rational map.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedLatticeMap (P : RootPairing ι ℚ X Y) (ψ : Y →ₗ[ℚ] Z)
    (K : Submodule ℤ Z) : associatedCocharacterLattice P ψ K →ₗ[ℤ] K :=
  ((ψ.restrictScalars ℤ).comp (associatedCocharacterLattice P ψ K).subtype).codRestrict K
    fun y ↦ y.property.2

@[simp] theorem associatedLatticeMap_coe (P : RootPairing ι ℚ X Y) (ψ : Y →ₗ[ℚ] Z)
    (K : Submodule ℤ Z) (y : associatedCocharacterLattice P ψ K) :
    (associatedLatticeMap P ψ K y : Z) = ψ y := rfl

theorem corootSpan_le_associatedCocharacterLattice (P : RootPairing ι ℚ X Y)
    [P.IsCrystallographic] (ψ : Y →ₗ[ℚ] Z) (K : Submodule ℤ Z)
    (hψ : ∀ i, ψ (P.coroot i) ∈ K) :
    P.corootSpan ℤ ≤ associatedCocharacterLattice P ψ K := by
  refine le_inf (corootSpan_le_integralCoweightLattice P) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  exact hψ i

theorem associatedCocharacterLattice_le_integralCoweightLattice
    (P : RootPairing ι ℚ X Y) (ψ : Y →ₗ[ℚ] Z) (K : Submodule ℤ Z) :
    associatedCocharacterLattice P ψ K ≤ integralCoweightLattice P :=
  inf_le_left

instance (P : RootPairing ι ℚ X Y) (ψ : Y ≃ₗ[ℚ] Z) (K : Submodule ℤ Z)
    [Module.Finite ℤ K] :
    Module.Finite ℤ (associatedCocharacterLattice P (ψ : Y →ₗ[ℚ] Z) K) :=
  Module.Finite.of_injective (associatedLatticeMap P (ψ : Y →ₗ[ℚ] Z) K)
    (fun _ _ h ↦ Subtype.ext (ψ.injective (congrArg Subtype.val h)))

section IntegralRootDatum

variable (P : RootPairing ι ℚ X Y) (L : Submodule ℤ Y)
  (hL : L ≤ integralCoweightLattice P)

/-- A root acts on the cocharacter lattice by the original root-coroot pairing.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def rootOnCoweightLattice (i : ι) : Dual ℤ L :=
  LinearMap.restrictScalarsRange L.subtype (Algebra.linearMap ℤ ℚ)
    (show Function.Injective (Algebra.linearMap ℤ ℚ) from FaithfulSMul.algebraMap_injective ℤ ℚ)
    (P.root' i) fun y ↦ (mem_integralCoweightLattice_iff P y).mp (hL y.property) i

@[simp] theorem cast_rootOnCoweightLattice (i : ι) (y : L) :
    (rootOnCoweightLattice P L hL i y : ℚ) = P.toLinearMap (P.root i) y := by
  change (Algebra.linearMap ℤ ℚ) (rootOnCoweightLattice P L hL i y) = (P.root' i) (L.subtype y)
  simpa only [rootOnCoweightLattice] using
    (LinearMap.restrictScalarsRange_apply L.subtype (Algebra.linearMap ℤ ℚ)
      (show Function.Injective (Algebra.linearMap ℤ ℚ) from FaithfulSMul.algebraMap_injective ℤ ℚ)
      (P.root' i) (fun z : L ↦ (mem_integralCoweightLattice_iff P z).mp (hL z.property) i) y)

variable [P.IsRootSystem] [Module.Finite ℤ L]

/-- The root datum on an intermediate cocharacter lattice has character lattice
`Hom(L, ℤ)`, evaluation pairing, and the original roots and coroots.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def rootDatumOnCoweightLattice (hR : P.corootSpan ℤ ≤ L) :
    RootDatum ι (Dual ℤ L) L where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := by
    let : IsAddTorsionFree Y := IsAddTorsionFree.of_module_rat Y
    exact LinearMap.IsPerfPair.id
  root := ⟨rootOnCoweightLattice P L hL, fun i j hij ↦ P.root.injective <| by
    apply P.toPerfPair.injective
    apply LinearMap.ext_on (RootPairing.IsRootSystem.span_coroot_eq_top (P := P))
    rintro y ⟨k, rfl⟩
    have hk : P.coroot k ∈ L := hR (P.corootSpanMem ℤ k).property
    have he := congrArg (fun f : Dual ℤ L ↦ (f ⟨P.coroot k, hk⟩ : ℚ)) hij
    simpa using he⟩
  coroot := ⟨fun i ↦ ⟨P.coroot i, hR (P.corootSpanMem ℤ i).property⟩,
    fun _ _ h ↦ P.coroot.injective (congrArg Subtype.val h)⟩
  root_coroot_two i := Int.cast_injective (α := ℚ) <| by
    change (rootOnCoweightLattice P L hL i ⟨P.coroot i, _⟩ : ℚ) = ((2 : ℤ) : ℚ)
    rw [cast_rootOnCoweightLattice, P.root_coroot_two]
    norm_num
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := by
    ext y
    apply Int.cast_injective (α := ℚ)
    change ((rootOnCoweightLattice P L hL j y -
      rootOnCoweightLattice P L hL j ⟨P.coroot i, _⟩ *
      rootOnCoweightLattice P L hL i y : ℤ) : ℚ) =
      (rootOnCoweightLattice P L hL (P.reflectionPerm i j) y : ℚ)
    push_cast
    simpa [smul_eq_mul]
      using congrArg (fun x ↦ P.toLinearMap x y) (P.reflectionPerm_root i j)
  reflectionPerm_coroot i j := by
    apply Subtype.ext
    change P.coroot j -
      (rootOnCoweightLattice P L hL i ⟨P.coroot j, _⟩ : ℤ) • P.coroot i = _
    rw [← Int.cast_smul_eq_zsmul ℚ, cast_rootOnCoweightLattice]
    exact P.reflectionPerm_coroot i j

end IntegralRootDatum

section Normalization

variable (P : RootPairing ι ℚ X Y) [Fintype ι] [P.IsRootSystem]

/-- The squared root length relative to the squared length of a chosen long root.

Blueprint: unitary_shimura.normalized_coroot_form
-/
def relativeRootLength (long i : ι) : ℚ :=
  P.RootForm (P.root i) (P.root i) / P.RootForm (P.root long) (P.root long)

/-- The identification `Γ` of the weight space with the coweight space is the
polarization of the invariant root form normalized to give the chosen long
root squared length two.

Blueprint: unitary_shimura.normalized_coroot_form
-/
def normalizedWeightToCoweight (long : ι) : X ≃ₗ[ℚ] Y :=
  P.PolarizationEquiv.trans (LinearEquiv.smulOfNeZero ℚ Y
    (2 / P.RootForm (P.root long) (P.root long))
    (div_ne_zero two_ne_zero (RootPairing.IsAnisotropic.rootForm_root_ne_zero long)))

theorem normalizedWeightToCoweight_apply (long : ι) (x : X) :
    normalizedWeightToCoweight P long x =
      (2 / P.RootForm (P.root long) (P.root long)) • P.Polarization x := by
  change (2 / P.RootForm (P.root long) (P.root long)) • P.PolarizationEquiv x = _
  rw [P.polarizationEquiv_apply]

theorem normalizedWeightToCoweight_root (long i : ι) :
    normalizedWeightToCoweight P long (P.root i) = relativeRootLength P long i • P.coroot i := by
  have h := P.rootForm_self_smul_coroot i
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] at h
  rw [normalizedWeightToCoweight_apply, div_eq_mul_inv, mul_comm, ← smul_smul,
    ← h, relativeRootLength, div_eq_inv_mul, smul_smul]

theorem pairing_normalizedWeightToCoweight_symm (long : ι) (x y : X) :
    P.toLinearMap x (normalizedWeightToCoweight P long y) =
      P.toLinearMap y (normalizedWeightToCoweight P long x) := by
  simp only [normalizedWeightToCoweight_apply, map_smul, smul_eq_mul,
    P.toLinearMap_apply_apply_Polarization]
  exact congrArg (_ * ·) (P.rootForm_symmetric.eq y x)

theorem normalizedWeightToCoweight_reflection (long i : ι) (x : X) :
    normalizedWeightToCoweight P long (P.reflection i x) =
      P.coreflection i (normalizedWeightToCoweight P long x) := by
  have hpair : P.toLinearMap (P.root i) (normalizedWeightToCoweight P long x) =
      relativeRootLength P long i * P.toLinearMap x (P.coroot i) := by
    rw [pairing_normalizedWeightToCoweight_symm, normalizedWeightToCoweight_root, map_smul]
    rfl
  rw [P.reflection_apply, P.coreflection_apply, map_sub, map_smul,
    normalizedWeightToCoweight_root, smul_smul, hpair, mul_comm]
  rfl

/-- When the root system is retained, the rational map `Ψ` is twice the identity.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedScaling : Y ≃ₗ[ℚ] Y :=
  LinearEquiv.smulOfNeZero ℚ Y 2 two_ne_zero

/-- When the dual root system is used, the rational map `Ψ` is twice `Γ`.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedDualScaling (long : ι) : X ≃ₗ[ℚ] Y :=
  (normalizedWeightToCoweight P long).trans associatedScaling

@[simp] theorem associatedScaling_apply (y : Y) :
    associatedScaling y = (2 : ℚ) • y := rfl

@[simp] theorem associatedDualScaling_apply (long : ι) (x : X) :
    associatedDualScaling P long x = (2 : ℚ) • normalizedWeightToCoweight P long x := rfl

/-- The dual lattice map sends the associated coroot to twice the relative squared root length times the original coroot.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedDualScaling_root (long i : ι) :
    associatedDualScaling P long (P.root i) =
      (2 * relativeRootLength P long i) • P.coroot i := by
  rw [associatedDualScaling_apply, normalizedWeightToCoweight_root, smul_smul]

/-- The dual lattice map intertwines corresponding reflections in the root and coroot spaces.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedDualScaling_reflection (long i : ι) (x : X) :
    associatedDualScaling P long (P.reflection i x) = P.coreflection i (associatedDualScaling P long x) := by
  simp [normalizedWeightToCoweight_reflection]

omit [Fintype ι] [P.IsRootSystem] in
theorem corootSpan_le_associatedScaling_lattice [P.IsCrystallographic] :
    P.corootSpan ℤ ≤ associatedCocharacterLattice P
      (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
      (P.corootSpan ℤ) := by
  apply corootSpan_le_associatedCocharacterLattice
  intro i
  change (2 : ℚ) • P.coroot i ∈ P.corootSpan ℤ
  rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
  exact add_mem (P.corootSpanMem ℤ i).property (P.corootSpanMem ℤ i).property

theorem corootSpan_le_associatedDualScaling_lattice [P.IsCrystallographic] (long : ι)
    (hlength : ∀ i, relativeRootLength P long i = 1 ∨ relativeRootLength P long i = 1 / 2) :
    P.flip.corootSpan ℤ ≤ associatedCocharacterLattice P.flip
      (associatedDualScaling P long : X →ₗ[ℚ] Y) (P.corootSpan ℤ) := by
  apply corootSpan_le_associatedCocharacterLattice
  intro i
  change associatedDualScaling P long (P.root i) ∈ P.corootSpan ℤ
  rw [associatedDualScaling_root]
  rcases hlength i with h | h
  · rw [h, mul_one]
    rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact add_mem (P.corootSpanMem ℤ i).property (P.corootSpanMem ℤ i).property
  · rw [h, show (2 * (1 / 2) : ℚ) = 1 by norm_num, one_smul]
    exact (P.corootSpanMem ℤ i).property

omit [P.IsRootSystem] in
/-- Outside type `G₂`, the squared root lengths relative to a long root are one or one half.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem relativeRootLength_eq_one_or_half [P.IsNotG2] (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (i : ι) : relativeRootLength P long i = 1 ∨ relativeRootLength P long i = 1 / 2 := by
  let B := P.toInvariantForm
  obtain ⟨j, hj, hlj⟩ := P.exists_form_eq_form_and_form_ne_zero B long i
  have hne : P.pairingIn ℤ long j ≠ 0 := by
    intro hz
    apply hlj
    rw [B.apply_root_root_zero_iff, ← P.algebraMap_pairingIn ℤ, hz, map_zero]
  have hset := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed long j
  have h₁ := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) long j
  have h₂ := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) j long
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hset h₁ h₂
  have hratio := B.pairing_mul_eq_pairing_mul_swap long j
  rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ] at hratio
  change P.RootForm (P.root j) (P.root j) = P.RootForm (P.root i) (P.root i) at hj
  change (P.pairingIn ℤ j long : ℚ) * P.RootForm (P.root long) (P.root long) =
    (P.pairingIn ℤ long j : ℚ) * P.RootForm (P.root j) (P.root j) at hratio
  rw [hj] at hratio
  have hpos := P.rootForm_pos_of_ne_zero
    (show P.root long ∈ P.rootSpan ℚ from (P.rootSpanMem ℚ long).property) (P.ne_zero long)
  unfold relativeRootLength
  rw [div_eq_iff (ne_of_gt hpos), div_eq_iff (ne_of_gt hpos)]
  rcases hset with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    try omega
  all_goals rw [h.1, h.2] at hratio
  all_goals norm_num at hratio
  all_goals first | (left; linarith) | (right; linarith [hmax i])

omit [P.IsRootSystem] in
/-- In type `G₂`, the squared root lengths relative to a long root are one or one third.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem exists_relativeRootLength_eq_one_or_third [P.IsG2] :
    ∃ long : ι, ∀ i, relativeRootLength P long i = 1 ∨ relativeRootLength P long i = 1 / 3 := by
  let := RootPairing.IsG2.toEmbeddedG2 P
  let long := RootPairing.EmbeddedG2.long P
  let short := RootPairing.EmbeddedG2.short P
  have hlength := RootPairing.EmbeddedG2.long_eq_three_mul_short P.toInvariantForm
  change P.RootForm (P.root long) (P.root long) = 3 * P.RootForm (P.root short) (P.root short)
    at hlength
  have hpos := P.rootForm_pos_of_ne_zero
    (show P.root short ∈ P.rootSpan ℚ from (P.rootSpanMem ℚ short).property) (P.ne_zero short)
  have hne : P.RootForm (P.root long) (P.root long) ≠ P.RootForm (P.root short) (P.root short) := by
    linarith
  refine ⟨long, fun i ↦ ?_⟩
  have hi := P.toInvariantForm.apply_eq_or_of_apply_ne (i := long) (j := short) hne i
  have hlpos : 0 < P.RootForm (P.root long) (P.root long) := by linarith
  unfold relativeRootLength
  rw [div_eq_iff (ne_of_gt hlpos), div_eq_iff (ne_of_gt hlpos)]
  simp only [RootPairing.toInvariantForm_form] at hi
  rcases hi with hi | hi
  · left
    linarith
  · right
    linarith

omit [P.IsRootSystem] in
/-- In type `G₂`, the coweight lattice equals the coroot lattice.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem integralCoweightLattice_eq_corootSpan_of_isG2 [P.IsG2] :
    integralCoweightLattice P = P.corootSpan ℤ := by
  let := RootPairing.IsG2.toEmbeddedG2 P
  let long := RootPairing.EmbeddedG2.long P
  let short := RootPairing.EmbeddedG2.short P
  apply le_antisymm ?_ (corootSpan_le_integralCoweightLattice P)
  intro y hy
  obtain ⟨a, ha⟩ := (mem_integralCoweightLattice_iff P y).mp hy long
  obtain ⟨b, hb⟩ := (mem_integralCoweightLattice_iff P y).mp hy short
  change (a : ℚ) = P.toLinearMap (P.root long) y at ha
  change (b : ℚ) = P.toLinearMap (P.root short) y at hb
  let z := (2 * a + 3 * b) • P.coroot long + (a + 2 * b) • P.coroot short
  have hz : z ∈ P.corootSpan ℤ := by
    exact add_mem (Submodule.smul_mem _ _ (P.corootSpanMem ℤ long).property)
      (Submodule.smul_mem _ _ (P.corootSpanMem ℤ short).property)
  suffices hyz : y = z by simpa only [hyz] using hz
  apply P.flip.toPerfPair.injective
  apply LinearMap.ext_on (RootPairing.EmbeddedG2.span_eq_top P)
  intro x hx
  have hls : P.toLinearMap (P.root long) (P.coroot short) = -3 :=
    RootPairing.EmbeddedG2.pairing_long_short P
  have hsl : P.toLinearMap (P.root short) (P.coroot long) = -1 :=
    RootPairing.EmbeddedG2.pairing_short_long P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx
  · change x = P.root long at hx
    subst x
    change P.toLinearMap (P.root long) y = P.toLinearMap (P.root long) z
    simp only [z, map_add, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul,
      P.root_coroot_two, hls, ← ha]
    push_cast
    ring
  · subst x
    change P.toLinearMap (P.root short) y = P.toLinearMap (P.root short) z
    simp only [z, map_add, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul,
      P.root_coroot_two, hsl, ← hb]
    push_cast
    ring

theorem mem_integralCoweightLattice_normalizedWeightToCoweight_iff (long : ι)
    (hlen : ∀ i, relativeRootLength P long i = 1) (x : X) :
    normalizedWeightToCoweight P long x ∈ integralCoweightLattice P ↔
      x ∈ integralCoweightLattice P.flip := by
  rw [mem_integralCoweightLattice_iff, mem_integralCoweightLattice_iff]
  apply forall_congr'
  intro i
  rw [pairing_normalizedWeightToCoweight_symm, normalizedWeightToCoweight_root, hlen, one_smul]
  rfl

/-- The integral root datum of Definition 6.1 in the cases where the
rational root system is retained.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedRootDatum (P : RootPairing ι ℚ X Y) [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] :
    let L := associatedCocharacterLattice P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
      (P.corootSpan ℤ)
    RootDatum ι (Dual ℤ L) L :=
  rootDatumOnCoweightLattice P _ inf_le_left (corootSpan_le_associatedScaling_lattice P)

/-- The integral root datum of Definition 6.1 when the rational root system
is replaced by its dual.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
def associatedDualRootDatum [P.IsNotG2] (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long)) :
    let L := associatedCocharacterLattice P.flip (associatedDualScaling P long).toLinearMap
      (P.corootSpan ℤ)
    RootDatum ι (Dual ℤ L) L :=
  rootDatumOnCoweightLattice P.flip _ inf_le_left
    (corootSpan_le_associatedDualScaling_lattice P long (relativeRootLength_eq_one_or_half P long hmax))

/-- The associated datum with retained root system has the original
Cartan pairings, and both sides of the scaling identity are doubled.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedRootDatum_pairing_scale [P.IsCrystallographic] (i j : ι) :
    (2 : ℚ) * ((associatedRootDatum P).pairing i j : ℚ) = 2 * P.pairing i j := by
  let L := associatedCocharacterLattice P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
    (P.corootSpan ℤ)
  have hL : L ≤ integralCoweightLattice P := inf_le_left
  exact congrArg ((2 : ℚ) * ·) (cast_rootOnCoweightLattice P L hL i
    ((associatedRootDatum P).coroot j))

/-- For the associated dual datum, multiplying the Cartan entry by the
root multiplier gives the original entry times the coroot multiplier.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedDualRootDatum_pairing_scale [P.IsNotG2] (long : ι)
    (hmax : ∀ j, P.RootForm (P.root j) (P.root j) ≤ P.RootForm (P.root long) (P.root long))
    (i j : ι) :
    (2 * relativeRootLength P long i) * ((associatedDualRootDatum P long hmax).pairing i j : ℚ) =
      (2 * relativeRootLength P long j) * P.pairing i j := by
  let L := associatedCocharacterLattice P.flip (associatedDualScaling P long).toLinearMap
    (P.corootSpan ℤ)
  have hL : L ≤ integralCoweightLattice P.flip := inf_le_left
  have hp : ((associatedDualRootDatum P long hmax).pairing i j : ℚ) = P.pairing j i :=
    cast_rootOnCoweightLattice P.flip L hL i ((associatedDualRootDatum P long hmax).coroot j)
  rw [hp]
  have h := (P.toInvariantForm).pairing_mul_eq_pairing_mul_swap i j
  change P.pairing j i * P.RootForm (P.root i) (P.root i) =
    P.pairing i j * P.RootForm (P.root j) (P.root j) at h
  unfold relativeRootLength
  linear_combination (2 / P.RootForm (P.root long) (P.root long)) * h

end Normalization

/-- The transpose of the complex scalar extension of the prescribed rational
map evaluates on an associated coroot by the same coroot scaling factor.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem associatedParameterMap_apply_coroot (ψ : Y ≃ₗ[ℚ] Z) (y : Y) (z : Z) (τ : ℚ)
    (hψ : ψ y = τ • z) (ν : Dual ℂ (ℂ ⊗[ℚ] Z)) :
    (LinearEquiv.baseChange ℚ ℂ Y Z ψ).dualMap ν (1 ⊗ₜ[ℚ] y) =
      (τ : ℂ) * ν (1 ⊗ₜ[ℚ] z) := by
  change ν (LinearEquiv.baseChange ℚ ℂ Y Z ψ (1 ⊗ₜ[ℚ] y)) = _
  rw [LinearEquiv.baseChange_tmul, hψ, TensorProduct.tmul_smul]
  change ν ((τ : ℂ) • (1 ⊗ₜ[ℚ] z)) = _
  rw [map_smul, smul_eq_mul]

end Langlands.RealCoveringGroups
