import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCompactCartanCenter

/-! # Compact images from actual sign-evaluation naturality

This group-level assembly needs no target root-datum realization. The original
compact group is reached by its surjective sign map, and the source compact group
is the actual range of its sign evaluation.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open scoped commutatorElement

/-- Sign naturality and the integral commutator formula determine the actual
compact image. Neither a target lattice isomorphism nor a target datum is assumed. -/
theorem map_sign_range_eq_center_of_naturality
    {L K H G E : Type*} [AddCommGroup L] [AddCommGroup K]
    [Group H] [Group G] [Group E]
    (ψ : L →ₗ[ℤ] K) (B : LinearMap.BilinForm ℤ K)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (M : Subgroup G) (q : Multiplicative K →* M) (hq : Function.Surjective q)
    (q' : Multiplicative L →* H) (f : H →* G)
    (hf : ∀ x : L, f (q' (Multiplicative.ofAdd x)) =
      (q (Multiplicative.ofAdd (ψ x)) : G))
    (C : RealCoveringGroup.AlgebraicDoubleCover M E)
    (hcomm : ∀ (x y : K) (a b : E),
      C.proj a = q (Multiplicative.ofAdd x) →
      C.proj b = q (Multiplicative.ofAdd y) → ⁅a, b⁆ = C.z ^ B x y) :
    q'.range.map f = (Subgroup.center E).map (M.subtype.comp C.proj) := by
  let : CommGroup M := {
    (inferInstance : Group M) with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := hq a
      obtain ⟨y, rfl⟩ := hq b
      rw [← map_mul, ← map_mul, mul_comm] }
  let qs : Multiplicative L →* q'.range := q'.rangeRestrict
  have hqs : Function.Surjective qs := by
    rintro ⟨h, x, rfl⟩
    exact ⟨x, rfl⟩
  let F : q'.range →* M := (f.comp q'.range.subtype).codRestrict M (by
    rintro ⟨h, x, rfl⟩
    change f (q' x) ∈ M
    rw [show f (q' x) = (q (Multiplicative.ofAdd (ψ x.toAdd)) : G) from by simpa using hf x.toAdd]
    exact (q (Multiplicative.ofAdd (ψ x.toAdd))).property)
  have hF (x : L) : F (qs (Multiplicative.ofAdd x)) = q (Multiplicative.ofAdd (ψ x)) := by
    apply Subtype.ext
    exact hf x
  have hc := range_eq_map_center_of_lattice_evaluation ψ B hψ q hq qs hqs F hF C hcomm
  have he : q'.range.map f = F.range.map M.subtype := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨F ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨h, rfl⟩, rfl⟩
      exact ⟨h, h.property, rfl⟩
  rw [he, hc, Subgroup.map_map]

/-- Square-one membership identifies the original compact subgroup without a
cocharacter saturation or root-datum assumption. -/
theorem subgroup_eq_map_squareOne_of_membership
    {H G : Type*} [Group H] [Group G]
    (j : H →* G) (hj : Function.Injective j)
    (M : Subgroup G) (N : Subgroup H)
    (hM : ∀ x, x ∈ M ↔ x ∈ j.range ∧ x ^ 2 = 1)
    (hN : ∀ x, x ∈ N ↔ x ^ 2 = 1) : M = N.map j := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨y, rfl⟩, hy⟩ := (hM x).mp hx
    refine ⟨y, (hN y).mpr ?_, rfl⟩
    apply hj
    simpa only [map_pow, map_one] using hy
  · rintro ⟨y, hy, rfl⟩
    apply (hM (j y)).mpr
    exact ⟨⟨y, rfl⟩, by rw [← map_pow, (hN y).mp hy, map_one]⟩
end Langlands.RealCoveringGroups


