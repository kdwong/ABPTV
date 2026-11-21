import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityMap

/-! The full type B normalizer projects to the actual right compact normalizer. -/

noncomputable section

open Matrix Representation RealCoveringGroup

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false

variable {n : ℕ} {L R : Type*} [Group L] [Group R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nₘ" => orthogonalProductSplitNormalizer emb
local notation "s" => orthogonalProductSplitWeylAction emb

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (pL : L →* Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ)

local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "wᵣ" => typeBRightCompactNormalizerPermutation C
local notation "Dᵣ" => (wᵣ).ker
local notation "N" => (Nₘ).comap (pL.prodMap C.proj)
local notation "m" => (pL.prodMap C.proj).subgroupComap Nₘ

/-- The signed Weyl action of the actual compact product normalizer. -/
def typeBRightCompactProductWeylAction : N →* SignedPermutation J := (s).comp m

local notation "w" => typeBRightCompactProductWeylAction C pL
local notation "D" => (w).ker

/-- The right compact factor of the full type B normalizer belongs to
the actual right monomial normalizer. -/
def typeBRightCompactNormalizerProjection : N →* Nᵣ := by
  let p := (MonoidHom.snd L R).comp (N).subtype
  refine p.codRestrict Nᵣ (fun g ↦ ?_)
  change specialOrthogonalToSpecialLinear J (C.proj g.val.2) ∈
    specialLinearOrthogonalSubgroup J ⊓ Subgroup.normalizer (specialLinearDiagonalCartan J)
  exact (orthogonalProductTypeANormalizerProjection emb (m g)).property

local notation "p" => typeBRightCompactNormalizerProjection C pL

/-- The right permutation is the unsigned part of the full signed
type B action. -/
theorem typeBRightCompactNormalizerProjection_permutation (g : N) :
    wᵣ (p g) = (w g).right := by
  change typeACompactNormalizerPermutation
    (typeBRightCompactMatrixNormalizerProjection C (p g)) = _
  have he : typeBRightCompactMatrixNormalizerProjection C (p g) =
      orthogonalProductTypeANormalizerProjection emb (m g) := Subtype.ext rfl
  rw [he]
  exact orthogonalProductTypeANormalizerProjection_permutation emb (m g)

set_option backward.isDefEq.respectTransparency false in
/-- Every right monomial element lifts to a matched full compact
normalizer element with trivial Weyl sign component. -/
theorem exists_typeBRightCompactNormalizerProjection_lift
    (hL : Function.Surjective pL) (r : Nᵣ) :
    ∃ g : N, p g = r ∧ w g = ⟨1, wᵣ r⟩ := by
  let q := typeBRightCompactMatrixNormalizerProjection C r
  obtain ⟨a, ha, hw⟩ := exists_orthogonalProductTypeANormalizerProjection_lift
    (Equiv.sumComm J Unit) q
  change orthogonalProductTypeANormalizerProjection emb a = q at ha
  change s a = ⟨1, typeACompactNormalizerPermutation q⟩ at hw
  have hR : C.proj r.val = a.val.2 := by
    apply Subtype.ext
    have h := congrArg (fun g ↦ g.val.val) ha
    change a.val.2.val = (C.proj r.val).val at h
    exact h.symm
  obtain ⟨x, hx⟩ := hL a.val.1
  let g : N := ⟨(x, r.val), by
    change (pL x, C.proj r.val) ∈ Nₘ
    rw [hx, hR]
    exact a.property⟩
  have hm : m g = a := Subtype.ext (Prod.ext hx hR)
  refine ⟨g, Subtype.ext rfl, ?_⟩
  change s (m g) = ⟨1, wᵣ r⟩
  rw [hm, hw]
  rfl

/-- Projection of the full compact normalizer is onto the actual right
monomial normalizer. -/
theorem typeBRightCompactNormalizerProjection_surjective
    (hL : Function.Surjective pL) : Function.Surjective p := by
  intro r
  obtain ⟨g, hg, _⟩ := exists_typeBRightCompactNormalizerProjection_lift C pL hL r
  exact ⟨g, hg⟩

/-- The actual full type B Cartan maps onto the actual right covering
Cartan kernel. -/
theorem typeBRightCompactNormalizerProjection_map_cartan
    (hL : Function.Surjective pL) : (D).map p = Dᵣ := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    change wᵣ (p g) = 1
    rw [typeBRightCompactNormalizerProjection_permutation,
      show w g = 1 from hg]
    rfl
  · intro r hr
    obtain ⟨g, hgr, hw⟩ := exists_typeBRightCompactNormalizerProjection_lift C pL hL r
    refine Subgroup.mem_map.mpr ⟨g, ?_, hgr⟩
    change w g = 1
    rw [hw, show wᵣ r = 1 from hr]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- All signed Weyl elements occur in the actual full compact product
normalizer. -/
theorem typeBRightCompactProductWeylAction_surjective
    (hL : Function.Surjective pL) : Function.Surjective w := by
  intro σ
  obtain ⟨a, ha⟩ := typeB_splitWeylAction_surjective («J» := J) σ
  change s a = σ at ha
  obtain ⟨l, hl⟩ := hL a.val.1
  obtain ⟨r, hr⟩ := C.surjective a.val.2
  let g : N := ⟨(l, r), by
    change (pL l, C.proj r) ∈ Nₘ
    rw [hl, hr]
    exact a.property⟩
  have hm : m g = a := Subtype.ext (Prod.ext hl hr)
  refine ⟨g, ?_⟩
  change s (m g) = σ
  rw [hm, ha]

set_option backward.isDefEq.respectTransparency false in
/-- The full contravariant right-factor multiplicity inflates through
the unsigned permutation quotient of the full type B Weyl action. -/
def typeBRightCompactSingleFactorMultiplicityEquiv
    (hL : Function.Surjective pL)
    {F V X : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (μ : Representation ℂ R V) (μ₀ : Representation ℂ R F)
    (σ : Representation ℂ (Equiv.Perm J) X)
    (e : Representation.Equiv
      (normalizerMultiplicityRepresentation Dᵣ
        (μ.comp (Nᵣ).subtype) (μ₀.comp (Nᵣ).subtype))
      (σ.comp (typeBRightCompactWeylEquiv C).toMonoidHom)) :
    Representation.Equiv
      (normalizerMultiplicityRepresentation D
        (μ.comp ((MonoidHom.snd L R).comp (N).subtype))
        (μ₀.comp ((MonoidHom.snd L R).comp (N).subtype)))
      (σ.comp (SemidirectProduct.rightHom.comp (QuotientGroup.kerLift w))) := by
  have hm := typeBRightCompactNormalizerProjection_map_cartan C pL hL
  let q := QuotientGroup.map D Dᵣ p ((Subgroup.map_le_iff_le_comap).mp hm.le)
  let a := μ.comp (Nᵣ).subtype
  let b := μ₀.comp (Nᵣ).subtype
  let F := normalizerMultiplicityEquiv_comp_of_map_eq D Dᵣ p hm a b
  refine F.symm.trans (Representation.Equiv.mk e.toLinearEquiv (fun x ↦ ?_))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change e.toLinearMap.comp (normalizerMultiplicityRepresentation Dᵣ a b
    (QuotientGroup.mk (p g))) = (σ (w g).right).comp e.toLinearMap
  rw [← typeBRightCompactNormalizerProjection_permutation C pL g]
  exact e.isIntertwining' (q (QuotientGroup.mk g))

end Langlands.RealCoveringGroups
