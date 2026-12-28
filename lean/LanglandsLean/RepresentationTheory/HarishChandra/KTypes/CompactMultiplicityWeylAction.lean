import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactNormalizerCorrespondence

/-!
# The Weyl action on the compact multiplicity space

Home node: `unitary_shimura.compact_multiplicity_weyl_action`.
For `M = A ∩ K`, `N = K ∩ N_G(A)` and `W = N/M`, the multiplicity space
in ABPTV Definition 10.5 is `Hom_M(V_μ,F_δ)`. An extension `μ₀` of `δ`
acts with `μ` on this space by `f ↦ μ₀(n) ∘ f ∘ μ(n⁻¹)`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Representation

variable {G F V U : Type*} [Group G] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (A K : Subgroup G)

local notation "N" => K ⊓ Subgroup.normalizer A
local notation "D" => A.subgroupOf (K ⊓ Subgroup.normalizer A)
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)

/-- The space of equivariant maps from the restriction of `μ` to `δ`.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.compact_multiplicity_weyl_action
-/
abbrev CompactMultiplicity (δ : Representation ℂ ↥(A ⊓ K) F)
    (μ : Representation ℂ K V) :=
  IntertwiningMap (μ.comp iM) δ

variable {A K}

variable {δ : Representation ℂ ↥(A ⊓ K) F}
  {μ₀ : Representation ℂ K F} {μ : Representation ℂ K V}
  (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

/-- Identify the denominator of the Weyl quotient with the compact Cartan subgroup. -/
def compactDenominatorEquiv : D ≃* ↥(A ⊓ K) :=
  (normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))

set_option quotPrecheck false in
local notation "jM" =>
  (compactCartanNormalizerInclusion A K).comp (MulEquiv.subgroupCongr (inf_comm A K)).toMonoidHom

/-- Identify the denominator with the compact Cartan subgroup on both
sides of an intertwiner. Either representation may extend to the compact group. -/
def compactDenominatorHom (π : Representation ℂ ↥N V) (σ : Representation ℂ ↥N F)
    {α : Representation ℂ ↥(A ⊓ K) V} {β : Representation ℂ ↥(A ⊓ K) F}
    (hp : π.comp jM = α) (hq : σ.comp jM = β) :
    NormalizerMultiplicity D π σ ≃ₗ[ℂ] IntertwiningMap α β :=
  (normalizerMultiplicityEquivHom D π σ).trans
    { toFun := fun f ↦
        { toLinearMap := f.toLinearMap
          isIntertwining' := fun m ↦ by
            rw [← hp, ← hq]
            exact f.isIntertwining' ((compactDenominatorEquiv (A := A) (K := K)).symm m) }
      invFun := fun f ↦
        { toLinearMap := f.toLinearMap
          isIntertwining' := fun d ↦ by
            let m := compactDenominatorEquiv (A := A) (K := K) d
            change f.toLinearMap ∘ₗ (π.comp jM) m = (σ.comp jM) m ∘ₗ f.toLinearMap
            rw [hp, hq]
            exact f.isIntertwining' m }
      left_inv := fun f ↦ by ext v; rfl
      right_inv := fun f ↦ by ext v; rfl
      map_add' := fun f g ↦ by ext v; rfl
      map_smul' := fun c f ↦ by ext v; rfl }

private def multiplicityEquiv :=
  compactDenominatorHom (A := A) (K := K) (compactNormalizerTypeRestriction A K μ)
    (compactNormalizerTypeRestriction A K μ₀) (α := μ.comp iM) rfl hδ

/-- The Weyl representation on `Hom_M(V_μ,F_δ)` defined by the extension `μ₀`
in ABPTV Definition 10.5.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.compact_multiplicity_weyl_action
-/
def compactMultiplicityRepresentation :
    Representation ℂ (↥N ⧸ D) (CompactMultiplicity A K δ μ) :=
  (multiplicityEquiv (μ := μ) hδ).conjRingEquiv.toMonoidHom.comp
    (normalizerMultiplicityRepresentation D
      (compactNormalizerTypeRestriction A K μ) (compactNormalizerTypeRestriction A K μ₀))

/-- Equation (10.6) on the class of an actual compact normalizer element.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem compactMultiplicityRepresentation_apply (n : ↥N)
    (f : CompactMultiplicity A K δ μ) (v : V) :
    compactMultiplicityRepresentation hδ (QuotientGroup.mk n) f v =
      μ₀ (iN n) (f (μ (iN n⁻¹) v)) := rfl

/-- The inducing subgroup acts trivially under the quotient action.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem compactMultiplicityRepresentation_apply_denominator (m : ↥D) :
    compactMultiplicityRepresentation (μ := μ) hδ (QuotientGroup.mk (m : ↥N)) = 1 := by
  rw [(QuotientGroup.eq_one_iff _).mpr m.property, map_one]

/-- Identification of the Weyl action on intertwiners with the quotient action
on invariant linear maps.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.compact_multiplicity_weyl_action
-/
def compactMultiplicityRepresentationEquivNormalizer :
    Representation.Equiv
      (normalizerMultiplicityRepresentation D
        (compactNormalizerTypeRestriction A K μ) (compactNormalizerTypeRestriction A K μ₀))
      (compactMultiplicityRepresentation (μ := μ) hδ) := by
  let e := multiplicityEquiv (μ := μ) hδ
  refine Representation.Equiv.mk e (fun w ↦ LinearMap.ext fun f ↦ ?_)
  let ρ := normalizerMultiplicityRepresentation D
    (compactNormalizerTypeRestriction A K μ) (compactNormalizerTypeRestriction A K μ₀)
  change e (ρ w f) = e (ρ w (e.symm (e f)))
  rw [e.symm_apply_apply]

private def restrictEquiv {μ : Representation ℂ K V} {υ : Representation ℂ K U}
    (e : μ.Equiv υ) : Representation.Equiv (μ.comp iM) (υ.comp iM) :=
  Representation.Equiv.mk e.toLinearEquiv (fun m ↦ e.isIntertwining' (iM m))

/-- An equivalence of compact representations induces a Weyl equivalence on
their multiplicity spaces by precomposition with the inverse equivalence.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.compact_multiplicity_weyl_action
-/
def compactMultiplicityRepresentationCongr {υ : Representation ℂ K U}
    (e : μ.Equiv υ) :
    (compactMultiplicityRepresentation (μ := μ) hδ).Equiv
      (compactMultiplicityRepresentation (μ := υ) hδ) := by
  let r := restrictEquiv (A := A) e
  let L : CompactMultiplicity A K δ μ ≃ₗ[ℂ] CompactMultiplicity A K δ υ :=
    { toFun := fun f ↦ f.comp r.symm.toIntertwiningMap
      invFun := fun f ↦ f.comp r.toIntertwiningMap
      left_inv := fun f ↦ by ext v; exact congrArg f (e.symm_apply_apply v)
      right_inv := fun f ↦ by ext v; exact congrArg f (e.apply_symm_apply v)
      map_add' := fun f g ↦ by ext v; rfl
      map_smul' := fun c f ↦ by ext v; rfl }
  refine Representation.Equiv.mk L ?_
  intro w
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  ext f v
  change (compactMultiplicityRepresentation hδ (QuotientGroup.mk n) f) (e.symm v) =
    (compactMultiplicityRepresentation hδ (QuotientGroup.mk n) (L f)) v
  rw [compactMultiplicityRepresentation_apply, compactMultiplicityRepresentation_apply]
  change μ₀ (iN n) (f (μ (iN n⁻¹) (e.symm v))) =
    μ₀ (iN n) (f (e.symm (υ (iN n⁻¹) v)))
  exact congrArg (fun x ↦ μ₀ (iN n) (f x))
    (IntertwiningMap.isIntertwining υ μ e.symm.toIntertwiningMap (iN n⁻¹) v).symm

end Langlands.RealCoveringGroups
