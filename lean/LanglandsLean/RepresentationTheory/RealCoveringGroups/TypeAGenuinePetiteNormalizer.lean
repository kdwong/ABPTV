import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyPlaneRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups

/-! # The permutation quotient of the covered special linear normalizer -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J E : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Group E]

local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup J ℝ) E)

local notation "Ac" => C.preimage A
local notation "Kc" => C.preimage K
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N

/-- Projection of the covered normalizer identifies its quotient with
the permutation group on the coordinate lines. -/
def coveredTypeACompactWeylEquiv : (↥N ⧸ D) ≃* Equiv.Perm J :=
  (normalizerQuotientComapEquiv C.proj C.surjective A K).trans
    (typeACompactWeylEquiv (ι := J))

/-- In the covered quotient a quarter turn, in either orientation,
is the transposition of its two coordinate lines. -/
theorem coveredTypeACompactWeylEquiv_quarter {U : Type*} [Fintype U] [DecidableEq U]
    (e : (Fin 2 ⊕ U) ≃ J) (q : ↥N) (ε : Bool)
    (hq : C.proj q.val = specialOrthogonalToSpecialLinear J
      (typeACompactPlaneRotation e (if ε then Real.pi / 2 else -(Real.pi / 2)))) :
    Langlands.RealCoveringGroups.coveredTypeACompactWeylEquiv C (QuotientGroup.mk q) =
      Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  let f := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  let η (t : ℝ) : K := f (typeACompactPlaneRotation e (if ε then t else -t))
  have hη : η = (f ∘ typeACompactPlaneRotation e) ∨
      η = (fun t ↦ f (typeACompactPlaneRotation e (-t))) := by
    cases ε
    · right
      funext t
      rfl
    · left
      funext t
      rfl
  obtain ⟨v, hv, hperm⟩ := exists_typeACompactNormalizer_signedQuarter e η hη
  have hqv : C.proj q.val = v.val := hq.trans hv.symm
  have hn : C.proj q.val ∈ K ⊓ Subgroup.normalizer (A : Set G) := hqv.symm ▸ v.property
  let v' : ↥(K ⊓ Subgroup.normalizer (A : Set G)) := ⟨C.proj q.val, hn⟩
  change typeACompactWeylEquiv (QuotientGroup.mk v') = _
  have hq' : v' = v := by
    apply Subtype.ext
    exact hqv
  rw [hq', typeACompactWeylEquiv_mk]
  exact hperm

end Langlands.RealCoveringGroups
