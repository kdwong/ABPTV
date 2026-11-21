import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitFactorComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedFactorSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility

/-! # The compact extension on the connected Levi factor source -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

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

/-- The equivalence over the base transports the normalized inducing
action with its Cartan coefficient, parameter, and positive-root half-sum.
The source retraction has connected kernel and the target Cartan is discrete.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem normalizedInducingRepresentation_comp_of_coveringEquiv
    {G Q E A V : Type*} [Group G] [Group Q] [Group E]
    [TopologicalSpace Q] [TopologicalSpace E]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℂ V]
    (p : Q →* G) (q : E →* G) (e : Q ≃ₜ* E) (he : ∀ x, q (e x) = p x)
    {M B : Subgroup G} (hMB : M ≤ B) [DiscreteTopology (M.comap q)]
    (mQ : B.comap p →* M.comap p) (mE : B.comap q →* M.comap q)
    [ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion (Subgroup.comap_mono hMB)) =
      MonoidHom.id (M.comap p))
    (hE : mE.comp (Subgroup.inclusion (Subgroup.comap_mono hMB)) =
      MonoidHom.id (M.comap q))
    (logA : B →* Multiplicative A) (τ : Representation ℂ (M.comap p) V)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let eB := coveringPreimageContinuousMulEquiv p q e he B
    let eM := coveringPreimageContinuousMulEquiv p q e he M
    let logQ := logA.comp (p.subgroupComap B)
    let logE := logA.comp (q.subgroupComap B)
    (normalizedInducingRepresentation mE logE (τ.comp eM.symm.toMonoidHom)
      positiveRoots ν).comp eB.toMonoidHom =
      normalizedInducingRepresentation mQ logQ τ positiveRoots ν := by
  classical
  intro eB eM logQ logE
  let iQ : M.comap p →* B.comap p := Subgroup.inclusion (Subgroup.comap_mono hMB)
  let iE : M.comap q →* B.comap q := Subgroup.inclusion (Subgroup.comap_mono hMB)
  have hM : (mE.comp eB.toMonoidHom).comp iQ = eM.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change mE (eB (iQ x)) = eM x
    exact DFunLike.congr_fun hE (eM x)
  have hm := compactCartanRetraction_comp_eq_of_connected_ker
    mE mQ iQ hQ eB.toMonoidHom eB.continuous hmE eM.toMonoidHom hM
  have hlog (b : B.comap p) : (logQ b).toAdd = (logE (eB b)).toAdd :=
    congrArg (fun x : B ↦ (logA x).toAdd) (Subtype.ext (he b).symm)
  have hτ : (τ.comp eM.symm.toMonoidHom).comp eM.toMonoidHom = τ := by
    apply MonoidHom.ext
    intro x
    exact congrArg τ (eM.symm_apply_apply x)
  have h := normalizedInducingRepresentation_comp_eq_of_cartan_maps
    eB.toMonoidHom eM.toMonoidHom mQ mE logQ logE (LinearEquiv.refl ℝ A)
    (fun b ↦ (DFunLike.congr_fun hm b).symm) hlog
    (τ.comp eM.symm.toMonoidHom) positiveRoots ν
  simpa only [LinearEquiv.refl_toLinearMap, LinearMap.comp_id, Finset.image_id', hτ] using h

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

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The selected coefficient on a connected factor source has a genuine
smooth compact extension on that same source. Construct it on the
prescribed cover and pull it back through the equivalence over the base.
It restricts literally to the selected coefficient and has the
pseudospherical level for the transported rotations.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_genuineCompact_extension_on_connectedLeviFactor
    {EG EK EK' ET G E Q R V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EK'] [NormedSpace ℝ EK'] [FiniteDimensional ℝ EK']
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E]
    [Group Q] [TopologicalSpace Q]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover G E) (hD : IsTopologicalDoubleCover D)
    (p : Q →* G) (e : Q ≃ₜ* E) (he : ∀ x, D.proj (e x) = p x)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace EK (D.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (D.preimage (cartanFixedSubgroup θ))]
    [ChartedSpace EK' ((cartanFixedSubgroup θ).comap p)]
    [LieGroup 𝓘(ℝ, EK') ∞ ((cartanFixedSubgroup θ).comap p)]
    (hKproj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞
      (D.proj.comp (D.preimage (cartanFixedSubgroup θ)).subtype))
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [(IsKilling.rootSystem a).IsIrreducible]
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hsi))
    (hneg : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (f : a.root → RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    (ρ : G →* Rˣ) (hρ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (τ : Representation ℂ ((compactCartanIntersection θ B).comap p) V)
    [Representation.IsIrreducible τ] :
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ B
    let eK : K.comap p ≃ₜ* D.preimage K := coveringPreimageContinuousMulEquiv p D.proj e he K
    let eM : M.comap p ≃ₜ* D.preimage M := coveringPreimageContinuousMulEquiv p D.proj e he M
    let j : M.comap p →* K.comap p := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let rotQ (α : a.root) (t : ℝ) := eK.symm (rot α t)
    let hzero : ∀ α : a.root, rotQ α 0 = 1 := fun α ↦
      (congrArg (fun x : D.preimage K ↦ eK.symm x)
        (hR.2.2.2.2.2 α).2.1.2.1).trans eK.symm.map_one
    (∀ α, ¬ Module.End.HasEigenvalue (τ (eM.symm (prescribedRootElements hR α))) (-1)) →
    τ (eM.symm (preimageCover D M).z) = -1 →
    (∀ α t, p (rotQ α t) = D.proj (rot α t)) ∧
    (∀ α, j (eM.symm (prescribedRootElements hR α)) = rotQ α Real.pi) ∧
    (∀ α, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK') ∞ (rotQ α)) ∧
    ∃ (μ : Representation ℂ (D.preimage K) V)
      (hμQ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK'))
        (inferInstance : Module.Finite ℂ V) (μ.comp eK.toMonoidHom)),
      μ.comp (coveredCartanInclusion hR) = τ.comp eM.symm.toMonoidHom ∧
      (preimageCover D K).IsGenuine μ ∧
      (μ.comp eK.toMonoidHom).comp j = τ ∧
      Representation.IsIrreducible (μ.comp eK.toMonoidHom) ∧
      (μ.comp eK.toMonoidHom) (eK.symm (preimageCover D K).z) = -1 ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ V)
        (μ.comp eK.toMonoidHom) hμQ
        (fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, EK')) (rotQ α) (hzero α)) (1 / 2) := by
  intro K M eK eM j rotQ hzero hspec hsign
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : CompleteSpace EK' := FiniteDimensional.complete ℝ EK'
  have heK : ContMDiff 𝓘(ℝ, EK') 𝓘(ℝ, EK) ∞ (eK : K.comap p → D.preimage K) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.toMonoidHom eK.continuous
  have heK' : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EK') ∞ (eK.symm : D.preimage K → K.comap p) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.symm.toMonoidHom eK.symm.continuous
  have hr (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ (rot α) :=
    (hR.2.2.2.2.2 α).2.1.1
  have hrQ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK') ∞ (rotQ α) := heK'.comp (hr α)
  let τE := τ.comp eM.symm.toMonoidHom
  have hirr : Representation.IsIrreducible τE :=
    (irreducible_comp_surjective_iff eM.symm.toMonoidHom eM.symm.surjective τ).mpr inferInstance
  have hτE : IsPseudosphericalMType hR τE := ⟨hirr, hspec⟩
  let base := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem a))
  obtain ⟨μ, ⟨hμ, hres, hiμ, hlevel⟩, _⟩ :=
    existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
      hR hD hKproj hneg ρ hρ hρi base f hf hdf hcomm τE hτE hCartan
      (inferInstance : Module.Finite ℂ V) (Module.finBasis ℂ V).equivFun hgenM
  have hzE : μ (preimageCover D K).z = -1 :=
    (DFunLike.congr_fun hres (preimageCover D M).z).trans hsign
  have hzG : (preimageCover D K).IsGenuine μ := by
    intro v
    exact congrArg (fun A : Module.End ℂ V ↦ A v) hzE
  let hμQ := hμ.comp eK.toMonoidHom heK
  refine ⟨?_, ?_, hrQ, μ, hμQ, hres, hzG, ?_, ?_, ?_, ?_⟩
  · intro α t
    have hx := he (e.symm ((rot α t : D.preimage K) : E))
    rw [e.apply_symm_apply] at hx
    exact hx.symm
  · intro α
    exact Subtype.ext rfl
  · apply MonoidHom.ext
    intro x
    have hj : eK (j x) = coveredCartanInclusion hR (eM x) := Subtype.ext rfl
    change μ (eK (j x)) = τ x
    rw [hj]
    exact (DFunLike.congr_fun hres (eM x)).trans (congrArg τ (eM.symm_apply_apply x))
  · exact (irreducible_comp_surjective_iff eK.toMonoidHom eK.surjective μ).mpr hiμ
  · change μ (eK (eK.symm (preimageCover D K).z)) = -1
    rw [eK.apply_symm_apply, hzE]
  · exact hasRepresentationLevelAtMost_comp_of_restricted_rotations
      inferInstance μ hμ eK.toMonoidHom heK id rot rotQ hr hrQ
      (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) hzero
      (fun α t ↦ eK.apply_symm_apply (rot α t)) (1 / 2) hlevel

end Langlands.RealCoveringGroups
