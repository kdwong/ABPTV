import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalMultiplicityPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionHaarPairing
import Mathlib.Analysis.Complex.Order

/-! # Original multiplicity forms for scalar inducing representations

Home entry: `unitary_shimura.compact_multiplicity_weyl_action`.
The compact Frobenius isomorphisms and positive Haar pairing are the existing
ones for the prescribed normalized principal series. Postcomposition by the
original intertwiner induces its action on the same compact multiplicity.
The Haar formula for the original invariant form implies the finite-trace
identity, Hermitian symmetry and nonnegativity. The inducing representation
is arbitrary and may be genuine.

`Multiplicative A` regards the additive split Cartan as a multiplicative
group, the codomain of the original logarithm homomorphism.
-/

noncomputable section

open Representation MeasureTheory Module
open scoped ContDiff Manifold ComplexOrder TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The original compact multiplicity has the positive Haar trace pairing
for every scalar inducing representation. -/
theorem exists_character_compactMultiplicity_haar_pairing
    {G EK HK U ι : Type*} [Group G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace HK K]
    (IK : ModelWithCorners ℝ EK HK)
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [AddCommGroup U] [Module ℂ U] [Fintype ι]
    (δ : Representation ℂ ↥(A ⊓ K) ℂ)
    (ρ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hU ρ) (e : Basis ι ℂ U)
    (dk : Measure K) [IsFiniteMeasure dk]
    [Measure.IsOpenPosMeasure dk] [Measure.IsMulRightInvariant dk] :
    ∃ c : InnerProductSpace.Core ℂ (CompactMultiplicity A K δ ρ),
      ∀ f g, c.inner f g =
        ∑ j, ∫ k, inner ℂ (f (ρ k (e j))) (g (ρ k (e j))) ∂dk := by
  classical
  let i : ↥(A ⊓ K) →* K := Subgroup.inclusion inf_le_right
  let P := smoothLocallyFinitePart IK (coind i δ)
  let E : (ρ.IntertwiningMap P.toRepresentation) ≃ₗ[ℂ]
      CompactMultiplicity A K δ ρ :=
    smoothCompactCoinducedIntertwiningEquiv i ρ δ hU hρ
  let Φ : CompactMultiplicity A K δ ρ →ₗ[ℂ] (U →ₗ[ℂ] P.toSubmodule) :=
    { toFun := fun f ↦ (E.symm f).toLinearMap
      map_add' := fun f g ↦ by ext u; rfl
      map_smul' := fun z f ↦ by ext u; rfl }
  have hΦ : Function.Injective Φ := by
    intro f g h
    apply E.symm.injective
    exact IntertwiningMap.ext h
  obtain ⟨b, hb, _⟩ := exists_compactInductionHaarPairing (IK := IK) i δ dk
  obtain ⟨c, hc⟩ := exists_multiplicity_pairing_of_original_compact_pairing b e Φ hΦ
  refine ⟨c, ?_⟩
  intro f g
  rw [hc]
  apply Finset.sum_congr rfl
  intro j _
  rw [hb]
  rfl

set_option quotPrecheck false

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG EB HB EK HK G A U ι : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [AddCommGroup U] [Module ℂ U] [Fintype ι]
  (S B K : Subgroup G) (IB : ModelWithCorners ℝ EB HB) (IK : ModelWithCorners ℝ EK HK)
  [ChartedSpace HB B] [LieGroup IB ∞ B] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
  [DiscreteTopology ↥(S ⊓ K)]
  (m : B →* ↥(S ⊓ K)) (logA : B →* Multiplicative A)
  (roots : Finset (A →ₗ[ℝ] ℝ))

variable (δ : Representation ℂ ↥(S ⊓ K) ℂ)
local notation "P(" ν ")" => normalizedPrincipalSeries IG B K m logA δ roots ν
local notation "d(" ν ")" => normalizedPrincipalSeriesLieAction IG B K m logA δ roots ν

local instance principalFormsAdd (ν : A →ₗ[ℝ] ℂ) : AddCommGroup P(ν).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

omit [LieGroup IB ∞ B] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual original normalized principal-series form induces the
finite-trace Hermitian form on the original compact multiplicity. The
evaluation isomorphisms and multiplicity action are constructed. -/
theorem exists_character_principalSeries_multiplicity_forms
    (rM : ↥(S ⊓ K) →* B) (hrM : ∀ x, (rM x : G) = (x : G))
    (hM : S ⊓ K = B ⊓ K)
    (hmr : m.comp rM = MonoidHom.id ↥(S ⊓ K))
    (hm : Continuous m)
    (hlogM : logA.comp rM = 1)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd))
    (hK : ContMDiff IK IG ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (ρ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hU ρ) (u : Basis ι ℂ U)
    (dk : Measure K) [IsFiniteMeasure dk]
    [Measure.IsOpenPosMeasure dk] [Measure.IsMulRightInvariant dk] :
    let M := CompactMultiplicity S K δ ρ
    ∃ (E : ∀ ν : A →ₗ[ℝ] ℂ, ρ.IntertwiningMap P(ν).toRepresentation ≃ₗ[ℂ] M)
      (c : InnerProductSpace.Core ℂ M),
      (∀ ν F v, E ν F v = (F v).val.val (1 : G)) ∧
      (∀ f g, c.inner f g =
        ∑ j, ∫ t, inner ℂ (f (ρ t (u j))) (g (ρ t (u j))) ∂dk) ∧
      ∀ (ν η : A →ₗ[ℝ] ℂ)
        (L : P(ν).toRepresentation.IntertwiningMap P(η).toRepresentation)
        (H : P(ν).toSubmodule →ₗ⋆[ℂ] P(ν).toSubmodule →ₗ[ℂ] ℂ),
        IsInvariantHermitianForm P(ν).toRepresentation (realLieAction d(ν)) H →
        (∀ v w, H v w = ∫ t, inner ℂ (v.val.val (t : G))
          ((L w).val.val (t : G)) ∂dk) →
        let T : Module.End ℂ M := (E η).toLinearMap.comp
          ((IntertwiningMap.llcomp ρ P(ν).toRepresentation P(η).toRepresentation L).comp
            (E ν).symm.toLinearMap)
        (∀ f g, c.inner f (T g) =
          ∑ j, H ((E ν).symm f (u j)) ((E ν).symm g (u j))) ∧
        (∀ f g, c.inner f (T g) = star (c.inner g (T f))) ∧
        ((∀ v, 0 ≤ H v v) → ∀ f, 0 ≤ c.inner f (T f)) := by
  classical
  intro M
  have hE (ν : A →ₗ[ℝ] ℂ) := exists_compactMultiplicityEquiv_normalizedPrincipalSeries
    (IG := IG) (IB := IB) (IK := IK) S B K rM hrM hM
    m hmr hm logA hlogM hlog hK b k hBK hb hk δ roots ρ hU hρ ν
  choose E he using hE
  obtain ⟨c, hc⟩ := exists_character_compactMultiplicity_haar_pairing S K IK δ ρ hU hρ u dk
  refine ⟨E, c, he, hc, ?_⟩
  intro ν η L H hH hform T
  have horbit (ξ : A →ₗ[ℝ] ℂ) (F : ρ.IntertwiningMap P(ξ).toRepresentation)
      (v : U) (t : K) : (F v).val.val (t : G) = E ξ F (ρ t v) := by
    have hi := congrArg (fun w : P(ξ).toSubmodule ↦ w.val.val (1 : G))
      (DFunLike.congr_fun (F.isIntertwining' t) v)
    change (F (ρ t v)).val.val (1 : G) = (F v).val.val (1 * (t : G)) at hi
    rw [one_mul] at hi
    exact hi.symm.trans (he ξ F (ρ t v)).symm
  have hsource (f : M) (v : U) (t : K) :
      ((E ν).symm f v).val.val (t : G) = f (ρ t v) := by
    rw [horbit, (E ν).apply_symm_apply]
  have htarget (f : M) (v : U) (t : K) :
      (L ((E ν).symm f v)).val.val (t : G) = T f (ρ t v) := by
    exact horbit η (L.comp ((E ν).symm f)) v t
  have htrace (f g : M) : c.inner f (T g) =
      ∑ j, H ((E ν).symm f (u j)) ((E ν).symm g (u j)) := by
    rw [hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [hform]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t ↦
      congrArg₂ (fun x y : ℂ ↦ inner ℂ x y)
        (hsource f (u j) t).symm (htarget g (u j) t).symm)
  refine ⟨htrace, ?_, ?_⟩
  · intro f g
    rw [htrace, htrace, star_sum]
    exact Finset.sum_congr rfl (fun j _ ↦
      (hH.1.eq ((E ν).symm g (u j)) ((E ν).symm f (u j))).symm)
  · intro hnon f
    rw [htrace]
    exact Finset.sum_nonneg (fun j _ ↦ hnon ((E ν).symm f (u j)))

omit [FiniteDimensional ℝ A] [CompactSpace K] [BorelSpace K]
  [MeasurableMul K] [DiscreteTopology ↥(S ⊓ K)] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The original evaluation equivalences and Haar pairing give the exact
multiplicity trace, its Hermitian symmetry, and its nonnegative diagonal.
No trace or adjoint identity is included among the hypotheses. -/
theorem character_principalSeries_multiplicity_forms
    (ρ : Representation ℂ K U) (u : Basis ι ℂ U) (dk : Measure K)
    (E : ∀ ν : A →ₗ[ℝ] ℂ, ρ.IntertwiningMap P(ν).toRepresentation ≃ₗ[ℂ]
      CompactMultiplicity S K δ ρ)
    (c : InnerProductSpace.Core ℂ (CompactMultiplicity S K δ ρ))
    (he : ∀ ν F v, E ν F v = (F v).val.val (1 : G))
    (hc : ∀ f g, c.inner f g =
      ∑ j, ∫ t, inner ℂ (f (ρ t (u j))) (g (ρ t (u j))) ∂dk) :
    ∀ (ν η : A →ₗ[ℝ] ℂ)
        (L : P(ν).toRepresentation.IntertwiningMap P(η).toRepresentation)
        (H : P(ν).toSubmodule →ₗ⋆[ℂ] P(ν).toSubmodule →ₗ[ℂ] ℂ),
        IsInvariantHermitianForm P(ν).toRepresentation (realLieAction d(ν)) H →
        (∀ v w, H v w = ∫ t, inner ℂ (v.val.val (t : G))
          ((L w).val.val (t : G)) ∂dk) →
        let T : Module.End ℂ (CompactMultiplicity S K δ ρ) := (E η).toLinearMap.comp
          ((IntertwiningMap.llcomp ρ P(ν).toRepresentation P(η).toRepresentation L).comp
            (E ν).symm.toLinearMap)
        (∀ f g, c.inner f (T g) =
          ∑ j, H ((E ν).symm f (u j)) ((E ν).symm g (u j))) ∧
        (∀ f g, c.inner f (T g) = star (c.inner g (T f))) ∧
        ((∀ v, 0 ≤ H v v) → ∀ f, 0 ≤ c.inner f (T f)) := by
  classical
  let M := CompactMultiplicity S K δ ρ
  intro ν η L H hH hform T
  have horbit (ξ : A →ₗ[ℝ] ℂ) (F : ρ.IntertwiningMap P(ξ).toRepresentation)
      (v : U) (t : K) : (F v).val.val (t : G) = E ξ F (ρ t v) := by
    have hi := congrArg (fun w : P(ξ).toSubmodule ↦ w.val.val (1 : G))
      (DFunLike.congr_fun (F.isIntertwining' t) v)
    change (F (ρ t v)).val.val (1 : G) = (F v).val.val (1 * (t : G)) at hi
    rw [one_mul] at hi
    exact hi.symm.trans (he ξ F (ρ t v)).symm
  have hsource (f : M) (v : U) (t : K) :
      ((E ν).symm f v).val.val (t : G) = f (ρ t v) := by
    rw [horbit, (E ν).apply_symm_apply]
  have htarget (f : M) (v : U) (t : K) :
      (L ((E ν).symm f v)).val.val (t : G) = T f (ρ t v) := by
    exact horbit η (L.comp ((E ν).symm f)) v t
  have htrace (f g : M) : c.inner f (T g) =
      ∑ j, H ((E ν).symm f (u j)) ((E ν).symm g (u j)) := by
    rw [hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [hform]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t ↦
      congrArg₂ (fun x y : ℂ ↦ inner ℂ x y)
        (hsource f (u j) t).symm (htarget g (u j) t).symm)
  refine ⟨htrace, ?_, ?_⟩
  · intro f g
    rw [htrace, htrace, star_sum]
    exact Finset.sum_congr rfl (fun j _ ↦
      (hH.1.eq ((E ν).symm g (u j)) ((E ν).symm f (u j))).symm)
  · intro hnon f
    rw [htrace]
    exact Finset.sum_nonneg (fun j _ ↦ hnon ((E ν).symm f (u j)))

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_character_compactMultiplicity_haar_pairing
#print axioms Langlands.RealCoveringGroups.exists_character_principalSeries_multiplicity_forms

#print axioms Langlands.RealCoveringGroups.character_principalSeries_multiplicity_forms
