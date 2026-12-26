import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalWeylPetiteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylPetiteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedWeylFamilies
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassEquality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence

/-! # The signed and two-row families in types B and C -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Function Set Module RootPairing

section SignedWeylFamily

open Representation

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base) {n : ℕ}

private theorem cartanMatrix_C_ne_zero_iff_B {i j : Fin (n + 1)} :
    CartanMatrix.C (n + 1) i j ≠ 0 ↔ CartanMatrix.B (n + 1) i j ≠ 0 := by
  rw [← CartanMatrix.B_transpose]
  simp only [Matrix.transpose_apply, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- The signed and two-row families are petite for the same based
identification in types B and C. -/
theorem signedSubset_and_twoRow_petite_of_based_weylEquiv
    (e : b.support ≃ Fin (n + 1))
    (hC : (∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j)) ∨
          (∀ i j, b.cartanMatrix i j = CartanMatrix.C (n + 1) (e i) (e j)))
    (q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (typeBStandardSimpleReflection n (e i)) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2) :
    (∀ k, IsPetiteWeylRepresentation P b
      ((signedSubsetRepresentation (ι := Fin (n + 1)) k).comp q.symm.toMonoidHom)) ∧
    (∀ k, IsPetiteWeylRepresentation P b
      ((twoRowDeletionKernel (ι := Fin (n + 1)) k).toRepresentation.comp
        (SemidirectProduct.rightHom.comp q.symm.toMonoidHom))) := by
  rcases hC with hC | hC
  · constructor
    · intro k
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        (signedSubsetRepresentation k) typeB_signedSubset_pair_eq_zero
    · intro k
      apply petite_comp_subrepresentation P b
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        ((unsignedSubsetRepresentation (ι := Fin (n + 1)) (k + 1)).comp
          SemidirectProduct.rightHom) typeB_unsignedSubset_pair_eq_zero
  · constructor
    · intro k
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        (signedSubsetRepresentation k) (fun i j hij hc ↦
          typeB_signedSubset_pair_eq_zero i j hij (cartanMatrix_C_ne_zero_iff_B.mp hc))
    · intro k
      apply petite_comp_subrepresentation P b
      exact petite_of_labelled_pair_test P b e _ hC (typeBStandardSimpleReflection n) q hq hG₂
        ((unsignedSubsetRepresentation (ι := Fin (n + 1)) (k + 1)).comp
          SemidirectProduct.rightHom) (fun i j hij hc ↦
          typeB_unsignedSubset_pair_eq_zero i j hij (cartanMatrix_C_ne_zero_iff_B.mp hc))

end SignedWeylFamily

end

open Equiv RootPairing Representation
open scoped ContDiff Manifold MonoidAlgebra

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "S" => SignedPermutation J

section Based

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]

private theorem typeBC_cartan_rank {t : TauCeti.DynkinType}
    (ht : t = .B (n + 1) ∨ t = .C (n + 1)) : t.rank = n + 1 := by
  rcases ht with rfl | rfl <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Proposition 9.2 with its converse for a specified signed permutation
realization that preserves the simple reflections. -/
theorem petiteWeyl_iff_signedSubset_or_twoRow
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t = .B (n + 1) ∨ t = .C (n + 1))
    (e : b.support ≃ Fin t.rank)
    (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (q : S ≃* P.weylGroup)
    (hq : ∀ i : b.support,
      q (typeBStandardSimpleReflection n (finCongr (typeBC_cartan_rank ht) (e i))) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ S U) [Representation.IsIrreducible ρ] :
    IsPetiteWeylRepresentation P b (ρ.comp q.symm.toMonoidHom) ↔
      (∃ d, d ≤ n + 1 ∧ Nonempty (ρ.Equiv (signedSubsetRepresentation (ι := J) d))) ∨
      (∃ k, 2 * k ≤ n + 1 ∧ Nonempty (ρ.Equiv (signedTwoRow n k))) := by
  have hρi : Representation.IsIrreducible (ρ.comp q.symm.toMonoidHom) :=
    (irreducible_comp_surjective_iff q.symm.toMonoidHom q.symm.surjective ρ).mpr inferInstance
  letI := hρi
  constructor
  · intro h
    obtain ⟨q', hq', ht'⟩ := petiteWeylRepresentation_typeBC_with_simple_reflections
      (P := P) (b := b) ht e he h
    have hqeq : q'.symm.toMonoidHom = q.symm.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense (TauCeti.weylGroup_eq_closure_simple P b).symm
      rintro _ ⟨i, rfl⟩
      change q'.symm (weylGroup.ofIdx P i) = q.symm (weylGroup.ofIdx P i)
      have hl := congrArg q'.symm (hq' i)
      have hr := congrArg q.symm (hq i)
      rw [q'.symm_apply_apply] at hl
      rw [q.symm_apply_apply] at hr
      exact hl.symm.trans hr
    have hqeq' : q' = q := by
      apply MulEquiv.symm_bijective.injective
      exact MulEquiv.toMonoidHom_injective hqeq
    subst q'
    have hcomp : (ρ.comp q.symm.toMonoidHom).comp q.toMonoidHom = ρ :=
      MonoidHom.ext fun g ↦ congrArg ρ (q.symm_apply_apply g)
    rw [hcomp] at ht'
    rcases ht' with h | h
    · obtain ⟨h⟩ := h
      exact Or.inl ⟨0, by omega, ⟨h.trans signedSubsetZeroEquivTrivial.symm⟩⟩
    · rcases h with ⟨k, hk, ⟨f⟩⟩ | ⟨d, hd, f⟩
      · exact Or.inr ⟨k + 1, hk, ⟨f⟩⟩
      · exact Or.inl ⟨d, hd, f⟩
  · intro h
    let e' := e.trans (finCongr (typeBC_cartan_rank ht))
    have hc : (∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e' i) (e' j)) ∨
        (∀ i j, b.cartanMatrix i j = CartanMatrix.C (n + 1) (e' i) (e' j)) := by
      rcases ht with rfl | rfl
      · exact Or.inl he
      · exact Or.inr he
    obtain ⟨hs, ht⟩ :=
      signedSubset_and_twoRow_petite_of_based_weylEquiv P b e' hc q hq hG₂
    rcases h with ⟨k, _, ⟨a⟩⟩ | ⟨(_ | k), _, ⟨a⟩⟩
    · exact petiteWeyl_of_equiv_pullback P b a q.symm.toMonoidHom (hs k)
    · let z := signedSubsetZeroEquivTrivial (n := n)
      let z' : Representation.Equiv (signedTwoRow n 0) (signedSubsetRepresentation (ι := J) 0) :=
        Representation.Equiv.mk z.symm.toLinearEquiv (fun g ↦ z.symm.isIntertwining' g)
      exact petiteWeyl_of_equiv_pullback P b (a.trans z') q.symm.toMonoidHom (hs 0)
    · exact petiteWeyl_of_equiv_pullback P b a q.symm.toMonoidHom (ht k)

end Based

section Occurrence

variable {G : Type*} [Group G] {A K : Subgroup G}

set_option quotPrecheck false
local notation "W" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set G)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))
local notation "M" => (A ⊓ K)
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)

variable {EK HK T F : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [AddCommGroup F] [Module ℂ F] [Finite ↥(A ⊓ K)]
  (Z : T → GroupLieAlgebra IK K) (δ : Representation ℂ ↥(A ⊓ K) F)
  [Representation.IsIrreducible δ] {μ₀ : Representation ℂ K F}
  (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

private local instance (V : FDRep ℂ K) : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance (V : FDRep ℂ K) : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- Occurrence of a specified Weyl representation is unchanged by replacing
a multiplicity representation by an equivariantly isomorphic one. -/
theorem embedding_iff_of_equiv {H X Y U : Type*} [Group H]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ H U} {r : Representation ℂ H X} {s : Representation ℂ H Y}
    (e : r.Equiv s) :
    (∃ f : IntertwiningMap ρ r, Function.Injective f) ↔
      (∃ f : IntertwiningMap ρ s, Function.Injective f) :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨e.toIntertwiningMap.comp f, e.injective.comp hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨e.symm.toIntertwiningMap.comp f, e.symm.injective.comp hf⟩⟩

local notation "Fμ" => fun (μ : FDRep ℂ K) ↦ compactMultiplicityRepresentation (μ := μ.ρ) hδ
local notation "Qd[" u "]" => fun d ↦ (signedSubsetRepresentation (ι := J) d).comp (MulEquiv.toMonoidHom u)
local notation "Pk[" u "]" => fun k ↦ (signedTwoRow n k).comp (MulEquiv.toMonoidHom u)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- For a fixed inducing type, the signed and two-row calculations imply the
set equality as soon as they exhaust the constituents and realize each row.
The exhaustion hypothesis allows reducible multiplicities. -/
theorem petiteWeylConstituents_eq_of_signed_multiplicities
    (u : W ≃* S)
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {t : TauCeti.DynkinType} (ht : t = .B (n + 1) ∨ t = .C (n + 1))
    (e : b.support ≃ Fin t.rank)
    (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j))
    (q : S ≃* P.weylGroup)
    (hq : ∀ i : b.support,
      q (typeBStandardSimpleReflection n (finCongr (typeBC_cartan_rank ht) (e i))) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2)
    (hexh : ∀ (μ : FDRep ℂ K) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
      Representation.IsIrreducible μ.ρ → HasRepresentationLevelAtMost _ μ.ρ hs Z 2 →
      ∀ (σ : FDRep ℂ W), Representation.IsIrreducible σ.ρ →
      (∃ f : IntertwiningMap σ.ρ (Fμ μ), Function.Injective f) →
      (∃ d, d ≤ n + 1 ∧ Nonempty (Representation.Equiv σ.ρ (Qd[u] d))) ∨
      (∃ k, 2 * k ≤ n + 1 ∧ Nonempty (Representation.Equiv σ.ρ (Pk[u] k))))
    (hQ : ∀ d, d ≤ n + 1 →
      ∃ (μ : FDRep ℂ K) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        Representation.IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hs Z 2 ∧
        ∃ f : IntertwiningMap (Qd[u] d) (Fμ μ), Function.Injective f)
    (hP : ∀ k, 2 * k ≤ n + 1 →
      ∃ (μ : FDRep ℂ K) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ),
        Representation.IsIrreducible μ.ρ ∧ HasRepresentationLevelAtMost _ μ.ρ hs Z 2 ∧
        ∃ f : IntertwiningMap (Pk[u] k) (Fμ μ), Function.Injective f) :
    petiteWeylConstituents A K Z δ hδ =
      petiteIrreducibleWeylTypes A K P b (u.trans q) := by
  apply petiteWeylConstituents_eq_of_iff
  intro σ hσ
  have hi : Representation.IsIrreducible (σ.ρ.comp u.symm.toMonoidHom) :=
    (irreducible_comp_surjective_iff u.symm.toMonoidHom u.symm.surjective σ.ρ).mpr hσ
  letI := hi
  rw [weylTypeMk_mem_petiteWeylConstituents_iff_of_finite A K Z δ hδ σ hσ]
  change _ ↔ IsPetiteWeylRepresentation P b
    ((σ.ρ.comp u.symm.toMonoidHom).comp q.symm.toMonoidHom)
  rw [petiteWeyl_iff_signedSubset_or_twoRow P b ht e he q hq hG₂]
  have hcmp (X : Type) [AddCommGroup X] [Module ℂ X] (r : Representation ℂ S X) :
      Nonempty (Representation.Equiv (σ.ρ.comp u.symm.toMonoidHom) r) ↔
        Nonempty (Representation.Equiv σ.ρ (r.comp u.toMonoidHom)) := by
    have h := nonempty_representationEquiv_comp_mulEquiv_iff u
      (σ.ρ.comp u.symm.toMonoidHom) r
    have hu : (σ.ρ.comp u.symm.toMonoidHom).comp u.toMonoidHom = σ.ρ :=
      MonoidHom.ext fun g ↦ congrArg σ.ρ (u.symm_apply_apply g)
    rw [hu] at h
    exact h.symm
  simp only [hcmp]
  constructor
  · rintro ⟨μ, hs, hi, hp, f, hf⟩
    exact hexh μ hs hi hp σ hσ ⟨f, hf⟩
  · rintro (⟨d, hd, ⟨a⟩⟩ | ⟨k, hk, ⟨a⟩⟩)
    · obtain ⟨μ, hs, hi, hp, f, hf⟩ := hQ d hd
      exact ⟨μ, hs, hi, hp, f.comp a.toIntertwiningMap, hf.comp a.injective⟩
    · obtain ⟨μ, hs, hi, hp, f, hf⟩ := hP k hk
      exact ⟨μ, hs, hi, hp, f.comp a.toIntertwiningMap, hf.comp a.injective⟩

end Occurrence

end Langlands.RealCoveringGroups
