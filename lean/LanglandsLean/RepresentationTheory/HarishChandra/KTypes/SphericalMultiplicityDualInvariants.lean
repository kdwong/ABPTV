import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity

/-! # Duality between spherical multiplicity and fixed vectors

Home node: unitary_shimura.spherical_multiplicity_dual_invariants.
-/

noncomputable section

open Representation
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G) [H.Normal] (ρ : Representation k G V)
  [Fintype H] [Invertible (Fintype.card H : k)]

local notation "ρH" => ρ.comp H.subtype
local notation "I" => Representation.invariants ρH
local notation "t" => Representation.trivial k G k
local notation "C" => NormalizerMultiplicity H ρ t

omit [H.Normal] in
private theorem averageMap_apply_right (h : H) (v : V) :
    (Representation.averageMap ρH) (ρH h v) = (Representation.averageMap ρH) v := by
  rw [Representation.averageMap, ← Representation.asAlgebraHom_single_one ρH h,
    ← Module.End.mul_apply, ← map_mul, GroupAlgebra.mul_average_right]

/-- Averaging preserves the value of an invariant linear functional. -/
theorem intertwiningMap_average {X M : Type*} [AddCommGroup X] [Module k X] [Group M]
    [Fintype M] [Invertible (Fintype.card M : k)] (τ : Representation k M X)
    (f : IntertwiningMap τ (Representation.trivial k M k)) (v : X) :
    f (τ.averageMap v) = f v := by
  have hf (g : M) : f (τ g v) = f v := f.isIntertwining _ _ g v
  have hsum : τ.averageMap v = ⅟(Fintype.card M : k) • ∑ g : M, τ g v := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
  rw [hsum, map_smul, map_sum]
  simp_rw [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [smul_smul, invOf_mul_self, one_smul]

omit [H.Normal] in
private theorem sphericalFunctional_average (f : C) (v : V) :
    f.val ((Representation.averageMap ρH) v) = f.val v :=
  intertwiningMap_average ρH (normalizerMultiplicityEquivHom H ρ t f) v

/-- Restriction to the fixed subspace identifies the spherical
multiplicity with the contragredient of the quotient action on fixed vectors.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.spherical_multiplicity_dual_invariants
-/
def normalizerSphericalMultiplicityEquivDualInvariants :
    Representation.Equiv (normalizerMultiplicityRepresentation H ρ t)
      ((ρ.quotientToInvariants H).dual) := by
  let R : C →ₗ[k] Module.Dual k I :=
    { toFun := fun f ↦ f.val.comp (I).subtype
      map_add' := fun f g ↦ by ext v; rfl
      map_smul' := fun a f ↦ by ext v; rfl }
  have hinj : Function.Injective R := by
    intro f g h
    apply Subtype.ext
    ext v
    have hv := congrArg (fun ℓ : Module.Dual k I ↦
      ℓ ⟨(Representation.averageMap ρH) v, (Representation.averageMap_invariant ρH) v⟩) h
    change f.val ((Representation.averageMap ρH) v) = g.val ((Representation.averageMap ρH) v) at hv
    simpa only [sphericalFunctional_average] using hv
  have hsurj : Function.Surjective R := by
    intro ℓ
    let a : V →ₗ[k] I := (Representation.averageMap ρH).codRestrict I (Representation.averageMap_invariant ρH)
    let f : IntertwiningMap ρH ((t).comp H.subtype) :=
      { toLinearMap := ℓ.comp a
        isIntertwining' := fun h ↦ by
          ext v
          change ℓ (a (ρH h v)) = ℓ (a v)
          exact congrArg ℓ (Subtype.ext (averageMap_apply_right H ρ h v)) }
    refine ⟨(normalizerMultiplicityEquivHom H ρ t).symm f, ?_⟩
    ext v
    change ℓ (a v.val) = ℓ v
    exact congrArg ℓ (Subtype.ext ((Representation.averageMap_id ρH) v.val v.property))
  let F : IntertwiningMap (normalizerMultiplicityRepresentation H ρ t)
      ((ρ.quotientToInvariants H).dual) :=
    { toLinearMap := R
      isIntertwining' := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        ext f v
        change (normalizerMultiplicityRepresentation H ρ t (QuotientGroup.mk g) f).val v.val =
          f.val ((ρ.quotientToInvariants H) (QuotientGroup.mk g)⁻¹ v).val
        rw [normalizerMultiplicityRepresentation_apply]
        rfl }
  exact F.ofBijective ⟨hinj, hsurj⟩

section InjectiveComparison

variable {W : Type*} [AddCommGroup W] [Module k W]

open scoped MonoidAlgebra

local instance sphericalMultiplicityAddCommGroup {U : Type*} [AddCommGroup U] [Module k U]
    (σ : Representation k G U) : AddCommGroup (NormalizerMultiplicity H σ t) :=
  Submodule.addCommGroup (NormalizerMultiplicity H σ t)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- An injective intertwiner induces an equivalence of spherical
multiplicities when the ambient multiplicity is irreducible and
the subrepresentation has a nonzero spherical multiplicity.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem exists_normalizerSphericalMultiplicity_equiv_of_injective_intertwiner
    (σ : Representation k G W)
    (hσ : IsSimpleModule k[G ⧸ H] (normalizerMultiplicityRepresentation H σ t).asModule)
    [Nontrivial C]
    (i : ρ.IntertwiningMap σ) (hi : Function.Injective i) :
    IsSimpleModule k[G ⧸ H] (normalizerMultiplicityRepresentation H ρ t).asModule ∧
      Nonempty (Representation.Equiv (normalizerMultiplicityRepresentation H σ t)
        (normalizerMultiplicityRepresentation H ρ t)) := by
  let Jₛ := Representation.invariants (σ.comp H.subtype)
  let u : I →ₗ[k] Jₛ :=
    (i.toLinearMap.comp (I).subtype).codRestrict Jₛ (fun v g ↦ by
      change σ g.val (i v.val) = i v.val
      rw [← i.isIntertwining]
      exact congrArg i (v.property g))
  have hu : Function.Injective u := by
    intro v w he
    exact Subtype.ext (hi (congrArg Subtype.val he))
  let d : IntertwiningMap ((σ.quotientToInvariants H).dual) ((ρ.quotientToInvariants H).dual) :=
    ⟨u.dualMap, by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      ext f v
      change f ((σ.quotientToInvariants H) (QuotientGroup.mk g)⁻¹ (u v)) =
        f (u ((ρ.quotientToInvariants H) (QuotientGroup.mk g)⁻¹ v))
      rw [← QuotientGroup.mk_inv]
      congr 1
      apply Subtype.ext
      exact (i.isIntertwining ρ σ g⁻¹ v.val).symm⟩
  let e := normalizerSphericalMultiplicityEquivDualInvariants H σ
  let f := normalizerSphericalMultiplicityEquivDualInvariants H ρ
  let a := f.symm.toIntertwiningMap.comp (d.comp e.toIntertwiningMap)
  have ha : Function.Surjective a :=
    f.symm.surjective.comp ((LinearMap.dualMap_surjective_of_injective hu).comp e.surjective)
  have hne : a ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : C)
    obtain ⟨w, hw⟩ := ha v
    intro he
    apply hv
    rw [← hw, he]
    rfl
  let φ := IntertwiningMap.equivLinearMapAsModule _ _ a
  have hφ : φ ≠ 0 := fun h ↦ hne ((LinearEquiv.map_eq_zero_iff _).mp h)
  let : IsSimpleModule k[G ⧸ H] (normalizerMultiplicityRepresentation H σ t).asModule := hσ
  have hi' : Function.Injective a := (LinearMap.injective_or_eq_zero φ).resolve_right hφ
  let B := a.ofBijective ⟨hi', ha⟩
  let q := LinearEquiv.ofBijective φ ⟨hi', ha⟩
  exact ⟨IsSimpleModule.congr q.symm, ⟨B⟩⟩

end InjectiveComparison

section Compact

variable {E X : Type*} [Group E] [AddCommGroup X] [Module ℂ X]
  (A K : Subgroup E) (μ : Representation ℂ K X)

local notation "S" => A.subgroupOf (K ⊓ Subgroup.normalizer A)

/-- For the actual compact normalizer quotient, the spherical
multiplicity is the contragredient of the Cartan-fixed representation.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.spherical_multiplicity_dual_invariants
-/
def sphericalCompactMultiplicityEquivDualInvariants
    [Fintype ↥S] [Invertible (Fintype.card ↥S : ℂ)] :
    Representation.Equiv
      (compactMultiplicityRepresentation (μ := μ) (trivial_comp_cartan_inclusion A K))
      (((compactNormalizerTypeRestriction A K μ).quotientToInvariants S).dual) :=
  (compactMultiplicityRepresentationEquivNormalizer (μ := μ)
    (trivial_comp_cartan_inclusion A K)).symm.trans
      (normalizerSphericalMultiplicityEquivDualInvariants S (compactNormalizerTypeRestriction A K μ))

end Compact


omit ρ H [H.Normal] [Fintype ↥H] [Invertible (Fintype.card ↥H : k)] in
/-- A nonzero invariant linear functional over a finite group yields an
injective intertwiner from the trivial representation.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem exists_trivial_intertwiner_of_invariant_functional
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (M : Type*) [Group M] [Fintype M] (τ : Representation ℂ M X)
    (f : IntertwiningMap τ (Representation.trivial ℂ M ℂ)) (hf : f ≠ 0) :
    ∃ j : IntertwiningMap (Representation.trivial ℂ M ℂ) τ, Function.Injective j := by
  classical
  let : Invertible (Fintype.card M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (by ext v; exact h v)
  let w := τ.averageMap v
  have hw := τ.averageMap_invariant v
  have havg : f w = f v := intertwiningMap_average τ f v
  have hw₀ : w ≠ 0 := fun hz ↦ hv (havg.symm.trans (hz ▸ map_zero f))
  let j : IntertwiningMap (Representation.trivial ℂ M ℂ) τ :=
    { toLinearMap := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight w
      isIntertwining' := by
        intro m
        apply LinearMap.ext
        intro z
        change z • w = τ m (z • w)
        rw [map_smul, hw m] }
  exact ⟨j, smul_left_injective ℂ hw₀⟩


/-- A nonzero fixed vector admits an invariant linear functional taking value one. -/
theorem exists_trivial_intertwiner_apply_eq_one_of_fixed
    {X M : Type*} [AddCommGroup X] [Module ℂ X] [Group M] [Fintype M]
    (τ : Representation ℂ M X) (x : X) (hx : x ≠ 0) (hfix : ∀ g : M, τ g x = x) :
    ∃ f : IntertwiningMap τ (Representation.trivial ℂ M ℂ), f x = 1 := by
  let : Invertible (Fintype.card M : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  refine ⟨⟨l.comp τ.averageMap, fun g ↦ LinearMap.ext fun y ↦ ?_⟩, ?_⟩
  · change l (τ.averageMap (τ g y)) = l (τ.averageMap y)
    congr 1
    rw [Representation.averageMap, ← Representation.asAlgebraHom_single_one τ g,
      ← Module.End.mul_apply, ← map_mul, GroupAlgebra.mul_average_right]
  · change l (τ.averageMap x) = 1
    rw [τ.averageMap_id x hfix, hl]

omit ρ H [H.Normal] [Fintype ↥H] [Invertible (Fintype.card ↥H : k)] in
/-- A nonzero fixed vector for a finite group yields a nonzero invariant
linear functional, by averaging a linear functional that pairs nontrivially
with the fixed vector.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem nontrivial_trivial_intertwiningMap_of_fixed
    {X M : Type*} [AddCommGroup X] [Module ℂ X] [Group M] [Fintype M]
    (τ : Representation ℂ M X) (x : X) (hx : x ≠ 0) (hfix : ∀ g : M, τ g x = x) :
    Nontrivial (IntertwiningMap τ (Representation.trivial ℂ M ℂ)) := by
  obtain ⟨u, hu⟩ := exists_trivial_intertwiner_apply_eq_one_of_fixed τ x hx hfix
  exact ⟨u, 0, fun he ↦ one_ne_zero (hu.symm.trans (congrArg (fun f ↦ f x) he))⟩

/-- A representation equivalence induces an equivalence of contragredients.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.spherical_multiplicity_dual_invariants
-/
def representationContragredientEquiv {G X Y : Type*} [Group G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G X} {σ : Representation ℂ G Y} (e : ρ.Equiv σ) :
    ρ.dual.Equiv σ.dual := by
  refine Representation.Equiv.mk e.toLinearEquiv.symm.dualMap ?_
  intro g
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro y
  change f (ρ g⁻¹ (e.symm y)) = f (e.symm (σ g⁻¹ y))
  exact congrArg f (e.symm.toIntertwiningMap.isIntertwining σ ρ g⁻¹ y).symm

end Langlands.RealCoveringGroups
