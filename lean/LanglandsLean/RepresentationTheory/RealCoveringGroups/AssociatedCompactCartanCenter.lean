import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImage

/-!
# The associated compact image on original group elements

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The sign-evaluation maps below take lattice elements to the actual compact
groups. Their surjectivity and compatibility transport the normalized
commutator calculation without replacing the compact groups by quotients.
`Multiplicative` only writes the source lattice additively defined group
operation in multiplicative notation.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open LinearMap (BilinForm)
open scoped commutatorElement

/-- Surjective sign evaluation, compatibility of the actual Cartan map,
and the normalized commutator formula identify its compact image with the
projection of the covering centre. No quotient-coordinate equivalence is
assumed or used in this comparison. -/
theorem range_eq_map_center_of_lattice_evaluation
    {L K G G' E : Type*} [AddCommGroup L] [AddCommGroup K]
    [CommGroup G] [Group G'] [Group E]
    (ψ : L →ₗ[ℤ] K) (B : BilinForm ℤ K)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (q : Multiplicative K →* G) (hq : Function.Surjective q)
    (q' : Multiplicative L →* G') (hq' : Function.Surjective q')
    (f : G' →* G) (hf : ∀ x : L, f (q' (Multiplicative.ofAdd x)) =
      q (Multiplicative.ofAdd (ψ x)))
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hcomm : ∀ (x y : K) (a b : E),
      C.proj a = q (Multiplicative.ofAdd x) →
      C.proj b = q (Multiplicative.ofAdd y) → ⁅a, b⁆ = C.z ^ B x y) :
    f.range = (Subgroup.center E).map C.proj := by
  have hz : orderOf C.z = 2 :=
    orderOf_eq_prime (by simpa only [pow_two] using C.z_mul_z) C.z_ne_one
  have hp (x y : K) :
      commutatorPairing C (q (Multiplicative.ofAdd x)) (q (Multiplicative.ofAdd y)) = 1 ↔
        (2 : ℤ) ∣ B x y := by
    obtain ⟨a, ha⟩ := C.surjective (q (Multiplicative.ofAdd x))
    obtain ⟨b, hb⟩ := C.surjective (q (Multiplicative.ofAdd y))
    rw [← Subtype.coe_inj, Subgroup.coe_one, ← ha, ← hb, commutatorPairing_apply_proj,
      hcomm x y a b ha hb, ← orderOf_dvd_iff_zpow_eq_one, hz]
    rfl
  have hr (x : K) : q (Multiplicative.ofAdd x) ∈ commutatorRadical C ↔
      ∀ y, (2 : ℤ) ∣ B x y := by
    rw [mem_commutatorRadical]
    constructor
    · intro h y
      exact (hp x y).mp (h _)
    · intro h g
      obtain ⟨y, rfl⟩ := hq g
      exact (hp x y.toAdd).mpr (h y.toAdd)
  rw [map_center_eq_commutatorRadical]
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := hq' a
    rw [show f (q' x) = q (Multiplicative.ofAdd (ψ x.toAdd)) from hf x.toAdd, hr]
    exact (hψ _).mp ⟨x.toAdd, rfl⟩
  · obtain ⟨x, rfl⟩ := hq g
    intro hx
    obtain ⟨y, hy⟩ := (hψ x.toAdd).mpr ((hr x.toAdd).mp hx)
    refine ⟨q' (Multiplicative.ofAdd y), ?_⟩
    rw [hf, hy]
    rfl

end Langlands.RealCoveringGroups
