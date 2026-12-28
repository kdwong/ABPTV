import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitFactorComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInducingPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointSubquotientDescent

/-! # The distinguished normalized Levi series on equivalent covers -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieModule RealCoveringGroup
open scoped ContDiff Manifold

/-- An equivalence commuting with projection restricts to the inverse
images of the same base subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def coveringPreimageContinuousMulEquiv
    {G R E : Type*} [Group G] [Group R] [Group E]
    [TopologicalSpace R] [TopologicalSpace E]
    (p : R →* G) (q : E →* G) (e : R ≃ₜ* E) (he : ∀ x, q (e x) = p x)
    (S : Subgroup G) : S.comap p ≃ₜ* S.comap q where
  toFun x := ⟨e x, by change q (e x) ∈ S; rw [he]; exact x.property⟩
  invFun y := ⟨e.symm y, by
    change p (e.symm y) ∈ S
    rw [← he (e.symm y), e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : R))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : E))
  map_mul' x y := Subtype.ext (e.map_mul (x : R) (y : R))
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence with the connected prescribed factor cover is over
the original factor projection. The inverse image of its distinguished
involution maps to the distinguished involution of the ambient cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_connectedLeviFactor_equiv_over_projection
    {H G V W : Type*} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace V] [IsTopologicalGroup V]
    [TopologicalSpace W] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (f : H →* G) (D : AlgebraicDoubleCover H W)
    (e : doubleCoverPullbackSubgroup C f ≃ₜ* W)
    (he : ∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x)
    (hz : e (doubleCoverPullback C f).z = D.z) :
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f)
    let p := (doubleCoverPullback C f).proj.comp R.subtype
    let g := (doubleCoverPullbackToTotal C f).comp R.subtype
    ∃ eR : R ≃ₜ* W, (∀ x, D.proj (eR x) = p x) ∧ g (eR.symm D.z) = C.z := by
  intro R p g
  obtain ⟨u, hu⟩ := exists_topologicalMulEquiv_connectedComponent_of_connected_equiv e
  have hval (y : W) : (u y : doubleCoverPullbackSubgroup C f) = e.symm y :=
    DFunLike.congr_fun hu y
  refine ⟨u.symm, ?_, ?_⟩
  · intro x
    have hx := hval (u.symm x)
    rw [u.apply_symm_apply] at hx
    have heq : e (x : doubleCoverPullbackSubgroup C f) = u.symm x :=
      (congrArg e hx).trans (e.apply_symm_apply (u.symm x))
    exact (congrArg D.proj heq.symm).trans (he x)
  · change doubleCoverPullbackToTotal C f (u D.z : doubleCoverPullbackSubgroup C f) = C.z
    rw [hval, ← hz, e.symm_apply_apply]
    rfl

end

open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
private theorem unitarizableDistinguished_iff_of_inductionTransport
    {Q E FQ FE V W : Type*}
    [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (e : Q ≃ₜ* E) (BQ KQ : Subgroup Q) (BE KE : Subgroup E)
    (eB : BQ ≃* BE) (eK : KQ ≃* KE)
    (heB : ∀ x : BQ, (eB x : E) = e (x : Q))
    (heK : ∀ x : KQ, (eK x : E) = e (x : Q))
    (σE : Representation ℂ BE V) (μ : Representation ℂ KE W) :
    let P := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FQ) KQ.subtype BQ.subtype
      (σE.comp eB.toMonoidHom)
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let R := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FE) KE.subtype BE.subtype σE
    let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    let dP := differentiatedInducedAction (I := 𝓘(ℝ, FQ)) KQ.subtype BQ.subtype (σE.comp eB.toMonoidHom)
    let dR := differentiatedInducedAction (I := 𝓘(ℝ, FE)) KE.subtype BE.subtype σE
    IsUnitarizableDistinguishedConstituent P.toRepresentation dP (μ.comp eK.toMonoidHom) ↔
      IsUnitarizableDistinguishedConstituent R.toRepresentation dR μ := by
  intro P instP R instR dP dR
  let j := e.toMonoidHom
  let de : Q ≃ₘ⟮𝓘(ℝ, FQ), 𝓘(ℝ, FE)⟯ E :=
    { e.toEquiv with
      contMDiff_toFun := TauCeti.Lie.contMDiff_of_continuous_monoidHom j e.continuous
      contMDiff_invFun := TauCeti.Lie.contMDiff_of_continuous_monoidHom
        e.symm.toMonoidHom e.symm.continuous }
  have hd : IsLocalDiffeomorph 𝓘(ℝ, FQ) 𝓘(ℝ, FE) ∞ j := de.isLocalDiffeomorph
  obtain ⟨r, c, _, hc, hcR⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph 𝓘(ℝ, FQ) 𝓘(ℝ, FE) j hd
  have hsub {S : Subgroup Q} {T : Subgroup E} (v : S ≃* T)
      (hv : ∀ x : S, (v x : E) = e (x : Q)) : S = T.comap j := by
    ext x
    constructor
    · intro hx
      change e x ∈ T
      exact (hv ⟨x, hx⟩) ▸ (v ⟨x, hx⟩).property
    · intro hx
      obtain ⟨y, hy⟩ := v.surjective ⟨e x, hx⟩
      have hxy : e (y : Q) = e x := (hv y).symm.trans (congrArg Subtype.val hy)
      exact (e.injective hxy) ▸ y.property
  let iB := MulEquiv.subgroupCongr (hsub eB heB)
  let iK := MulEquiv.subgroupCongr (hsub eK heK)
  have hB : (j.subgroupComap BE).comp iB.toMonoidHom = eB.toMonoidHom :=
    MonoidHom.ext fun x ↦ Subtype.ext (heB x).symm
  let σF := σE.comp (j.subgroupComap BE)
  obtain ⟨u, _, hu⟩ := exists_equiv_differentiatedInduction_of_surjective_localDiffeomorph
    𝓘(ℝ, FQ) 𝓘(ℝ, FE) j e.surjective hd BE KE σE
  let kF := (KE.comap j).subtype
  let bF := (BE.comap j).subtype
  obtain ⟨v, _, hv⟩ := exists_equiv_differentiatedInduction_comp_surjective
    𝓘(ℝ, FQ) kF bF σF iK.toMonoidHom iK.surjective
  obtain ⟨w, _, hw⟩ := exists_equiv_differentiatedInduction_inducing_comp_surjective
    𝓘(ℝ, FQ) (kF.comp iK.toMonoidHom) bF σF iB.toMonoidHom iB.surjective
  let u' : Representation.Equiv (R.toRepresentation.comp eK.toMonoidHom)
      ((smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FQ) kF bF σF).toRepresentation.comp
        iK.toMonoidHom) :=
    .mk u.toLinearEquiv (fun x ↦ by
      have hx : j.subgroupComap KE (iK x) = eK x := Subtype.ext (heK x).symm
      have h := u.toIntertwiningMap.isIntertwining' (iK x)
      change u.toIntertwiningMap.toLinearMap ∘ₗ R.toRepresentation (j.subgroupComap KE (iK x)) =
        (smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FQ) kF bF σF).toRepresentation (iK x) ∘ₗ
          u.toIntertwiningMap.toLinearMap at h
      rw [hx] at h
      exact h)
  let F := (u'.trans v.symm).trans w
  let P' := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FQ) KQ.subtype
    BQ.subtype (σF.comp iB.toMonoidHom)
  let : AddCommGroup P'.toSubmodule := Submodule.addCommGroup (R := ℂ) P'.toSubmodule
  let dP' := differentiatedInducedAction (I := 𝓘(ℝ, FQ)) KQ.subtype
    BQ.subtype (σF.comp iB.toMonoidHom)
  have hF (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, FQ) Q) (x : R.toSubmodule) :
      F (dR (c X) x) =
        differentiatedInducedAction (I := 𝓘(ℝ, FQ)) KQ.subtype BQ.subtype
          (σF.comp iB.toMonoidHom) X (F x) := by
    have hv' (y) : v.symm (differentiatedInducedAction (I := 𝓘(ℝ, FQ)) kF bF σF X y) =
        differentiatedInducedAction (I := 𝓘(ℝ, FQ)) (kF.comp iK.toMonoidHom) bF σF X
          (v.symm y) := by
      simpa only [v.apply_symm_apply, v.symm_apply_apply] using
        congrArg v.symm (hv X (v.symm y)).symm
    have hu' : u (dR (c X) x) =
        differentiatedInducedAction (I := 𝓘(ℝ, FQ)) kF bF σF X (u x) := by
      rw [hc X]
      exact hu X x
    change w (v.symm (u (dR (c X) x))) = _
    rw [hu', hv']
    exact hw X _
  have hFinv (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, FQ) Q) (x) :
      F.symm (differentiatedInducedAction (I := 𝓘(ℝ, FQ)) KQ.subtype
        BQ.subtype (σF.comp iB.toMonoidHom) X x) =
        dR (c X) (F.symm x) := by
    simpa only [F.apply_symm_apply, F.symm_apply_apply] using
      congrArg F.symm (hF X (F.symm x)).symm
  have hσ : σF.comp iB.toMonoidHom = σE.comp eB.toMonoidHom := by
    change (σE.comp (j.subgroupComap BE)).comp iB.toMonoidHom = _
    rw [MonoidHom.comp_assoc, hB]
  let U (σ : Representation ℂ BQ V) : Prop :=
    let Pσ := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FQ)
      KQ.subtype BQ.subtype σ
    let : AddCommGroup Pσ.toSubmodule := Submodule.addCommGroup (R := ℂ) Pσ.toSubmodule
    let dσ := differentiatedInducedAction (I := 𝓘(ℝ, FQ))
      KQ.subtype BQ.subtype σ
    IsUnitarizableDistinguishedConstituent Pσ.toRepresentation dσ (μ.comp eK.toMonoidHom)
  have hU : U (σF.comp iB.toMonoidHom) ↔
      IsUnitarizableDistinguishedConstituent R.toRepresentation dR μ :=
    isUnitarizableDistinguishedConstituent_iff_of_equiv
      P'.toRepresentation dP' R.toRepresentation dR eK r c hcR F.symm hFinv μ
  change U (σE.comp eB.toMonoidHom) ↔ _
  exact (Iff.of_eq (congrArg U hσ).symm).trans hU

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- Equivalent factor groups with compatible Borel logarithms have
equivalent unitarizability predicates for the distinguished normalized
constituents. The projection used to identify the subgroups may take
values in the ambient group.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
    {G Q E FQ FE A V W : Type*}
    [Group G] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (p : Q →* G) (q : E →* G) (e : Q ≃ₜ* E) (he : ∀ x, q (e x) = p x)
    {M B K : Subgroup G} (hMB : M ≤ B) [DiscreteTopology (M.comap q)]
    (mQ : B.comap p →* M.comap p) (mE : B.comap q →* M.comap q)
    [ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion (Subgroup.comap_mono hMB)) =
      MonoidHom.id (M.comap p))
    (hE : mE.comp (Subgroup.inclusion (Subgroup.comap_mono hMB)) =
      MonoidHom.id (M.comap q))
    (logQ : B.comap p →* Multiplicative A) (logE : B.comap q →* Multiplicative A)
    (hlog : ∀ b, logE (coveringPreimageContinuousMulEquiv p q e he B b) = logQ b)
    (τ : Representation ℂ (M.comap p) V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (μ : Representation ℂ (K.comap q) W) :
    let eK := coveringPreimageContinuousMulEquiv p q e he K
    let eM := coveringPreimageContinuousMulEquiv p q e he M
    let τE := τ.comp eM.symm.toMonoidHom
    let P := normalizedPrincipalSeries 𝓘(ℝ, FQ) (B.comap p) (K.comap p)
      mQ logQ τ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let R := normalizedPrincipalSeries 𝓘(ℝ, FE) (B.comap q) (K.comap q)
      mE logE τE positiveRoots ν
    let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p) (K.comap p)
      mQ logQ τ positiveRoots ν
    let dR := normalizedPrincipalSeriesLieAction 𝓘(ℝ, FE) (B.comap q) (K.comap q)
      mE logE τE positiveRoots ν
    IsUnitarizableDistinguishedConstituent P.toRepresentation dP (μ.comp eK.toMonoidHom) ↔
      IsUnitarizableDistinguishedConstituent R.toRepresentation dR μ := by
  intro eK eM τE P instP R instR dP dR
  let eB := coveringPreimageContinuousMulEquiv p q e he B
  let σE := normalizedInducingRepresentation mE logE τE positiveRoots ν
  have hσ : σE.comp eB.toMonoidHom =
      normalizedInducingRepresentation mQ logQ τ positiveRoots ν := by
    let iQ : M.comap p →* B.comap p := Subgroup.inclusion (Subgroup.comap_mono hMB)
    have hM : (mE.comp eB.toMonoidHom).comp iQ = eM.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      exact DFunLike.congr_fun hE (eM x)
    have hm := compactCartanRetraction_comp_eq_of_connected_ker
      mE mQ iQ hQ eB.toMonoidHom eB.continuous hmE eM.toMonoidHom hM
    apply MonoidHom.ext
    intro b
    change Complex.exp ((ν + _) (logE (eB b)).toAdd) • τ (eM.symm (mE (eB b))) =
      Complex.exp ((ν + _) (logQ b).toAdd) • τ (mQ b)
    rw [hlog b, show mE (eB b) = eM (mQ b) from DFunLike.congr_fun hm b, eM.symm_apply_apply]
  let U (σ : Representation ℂ (B.comap p) V) : Prop :=
    let Pσ := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, FQ) (K.comap p).subtype
      (B.comap p).subtype σ
    let : AddCommGroup Pσ.toSubmodule := Submodule.addCommGroup (R := ℂ) Pσ.toSubmodule
    let dσ := differentiatedInducedAction (I := 𝓘(ℝ, FQ)) (K.comap p).subtype
      (B.comap p).subtype σ
    IsUnitarizableDistinguishedConstituent Pσ.toRepresentation dσ (μ.comp eK.toMonoidHom)
  change U (normalizedInducingRepresentation mQ logQ τ positiveRoots ν) ↔ _
  rw [← hσ]
  exact unitarizableDistinguished_iff_of_inductionTransport e _ _ _ _
    eB.toMulEquiv eK.toMulEquiv (fun _ ↦ rfl) (fun _ ↦ rfl) σE μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- An equivalence over the base identifies the unitarizability predicates
for the two original normalized principal series and their matched compact
types. The two logarithms are pulled back from the same base Borel.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv
    {G Q E FQ FE A V W : Type*}
    [Group G] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (p : Q →* G) (q : E →* G) (e : Q ≃ₜ* E) (he : ∀ x, q (e x) = p x)
    {M B K : Subgroup G} (hMB : M ≤ B) [DiscreteTopology (M.comap q)]
    (mQ : B.comap p →* M.comap p) (mE : B.comap q →* M.comap q)
    [ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion (Subgroup.comap_mono hMB)) =
      MonoidHom.id (M.comap p))
    (hE : mE.comp (Subgroup.inclusion (Subgroup.comap_mono hMB)) =
      MonoidHom.id (M.comap q))
    (logA : B →* Multiplicative A) (τ : Representation ℂ (M.comap p) V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (μ : Representation ℂ (K.comap q) W) :
    let eK := coveringPreimageContinuousMulEquiv p q e he K
    let eM := coveringPreimageContinuousMulEquiv p q e he M
    let logQ := logA.comp (p.subgroupComap B)
    let logE := logA.comp (q.subgroupComap B)
    let τE := τ.comp eM.symm.toMonoidHom
    let P := normalizedPrincipalSeries 𝓘(ℝ, FQ) (B.comap p) (K.comap p)
      mQ logQ τ positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let R := normalizedPrincipalSeries 𝓘(ℝ, FE) (B.comap q) (K.comap q)
      mE logE τE positiveRoots ν
    let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap p) (K.comap p)
      mQ logQ τ positiveRoots ν
    let dR := normalizedPrincipalSeriesLieAction 𝓘(ℝ, FE) (B.comap q) (K.comap q)
      mE logE τE positiveRoots ν
    IsUnitarizableDistinguishedConstituent P.toRepresentation dP (μ.comp eK.toMonoidHom) ↔
      IsUnitarizableDistinguishedConstituent R.toRepresentation dR μ := by
  exact normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv_of_logarithm
    p q e he hMB mQ mE hmE hQ hE (logA.comp (p.subgroupComap B)) (logA.comp (q.subgroupComap B))
    (fun b ↦ congrArg logA (Subtype.ext (he b))) τ positiveRoots ν μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A topological group automorphism preserving the Borel, compact and
finite Cartan subgroups transports both coefficients of the original
normalized series. The invariant Borel logarithm and the equivariant
Cartan retraction preserve the parameter and the positive-root half-sum.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem normalizedPrincipalSeries_distinguished_unitarizable_iff_of_automorphism
    {G E A V W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (e : G ≃ₜ* G) (B K M : Subgroup G) (eB : B ≃* B) (eK : K ≃* K) (eM : M ≃* M)
    (heB : ∀ x : B, (eB x : G) = e (x : G))
    (heK : ∀ x : K, (eK x : G) = e (x : G))
    (m : B →* M) (ℓ : B →* Multiplicative A)
    (hm : ∀ x : B, m (eB x) = eM (m x)) (hℓ : ∀ x : B, ℓ (eB x) = ℓ x)
    (τ : Representation ℂ M V) (μ : Representation ℂ K W)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let τ' := τ.comp eM.toMonoidHom
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m ℓ τ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m ℓ τ' roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    IsUnitarizableDistinguishedConstituent Q.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m ℓ τ' roots ν) (μ.comp eK.toMonoidHom) ↔
    IsUnitarizableDistinguishedConstituent P.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m ℓ τ roots ν) μ := by
  intro τ' P Q addP addQ
  let σ := normalizedInducingRepresentation m ℓ τ roots ν
  have hσ : σ.comp eB.toMonoidHom = normalizedInducingRepresentation m ℓ τ' roots ν := by
    apply MonoidHom.ext
    intro x
    change Complex.exp ((ν + _) (ℓ (eB x)).toAdd) • τ (m (eB x)) =
      Complex.exp ((ν + _) (ℓ x).toAdd) • τ (eM (m x))
    rw [hm, hℓ]
  let U (σ' : Representation ℂ B V) : Prop :=
    let Q' := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E) K.subtype B.subtype σ'
    let : AddCommGroup Q'.toSubmodule := Submodule.addCommGroup (R := ℂ) Q'.toSubmodule
    IsUnitarizableDistinguishedConstituent Q'.toRepresentation
      (differentiatedInducedAction (I := 𝓘(ℝ, E)) K.subtype B.subtype σ') (μ.comp eK.toMonoidHom)
  change U (normalizedInducingRepresentation m ℓ τ' roots ν) ↔ _
  rw [← hσ]
  exact unitarizableDistinguished_iff_of_inductionTransport e B K B K eB eK heB heK σ μ

end Langlands.RealCoveringGroups
