import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries

/-! # The distinguished series of an already-selected covered Levi type -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance selectedFactorFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3300000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A Cartan type already selected in the ambient pullback has its
genuine compact extension and the distinguished constituent of the
normalized series for the same coefficient and parameter.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem exists_distinguishedGenuineFactor_of_selectedLeviCartan
    {EG EE EB EK ET G E G₀ E₀ A R V W : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EE] [NormedSpace ℝ EE] [CompleteSpace EE] [FiniteDimensional ℝ EE]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E]
    [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
    [Group G₀] [Group E₀]
    (D : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hD : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, EE)) D)
    (C : RealCoveringGroup.AlgebraicDoubleCover G₀ E₀) (N : Subgroup G₀)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace EB (D.preimage B)] [LieGroup 𝓘(ℝ, EB) ∞ (D.preimage B)]
    [ChartedSpace EK (D.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, EK) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (D.preimage (cartanFixedSubgroup θ))]
    [Finite (D.preimage (compactCartanIntersection θ B))]
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EE) ∞ (D.preimage (cartanFixedSubgroup θ)).subtype)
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
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hgenM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (hcomm : ∀ x y : borelThetaIntersection θ B, Commute (x : G) (y : G))
    (ρ : G →* Rˣ) (hρ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (F : E →* E₀) (hFz : F D.z = C.z)
    (L : D.preimage (compactCartanIntersection θ B) →* C.preimage N)
    (hL : (C.preimage N).subtype.comp L =
      F.comp (D.preimage (compactCartanIntersection θ B)).subtype)
    (δ : Representation ℂ (C.preimage N) W) (hδ : (preimageCover C N).IsGenuine δ)
    (hend : ∀ α, ¬ Module.End.HasEigenvalue ((δ.comp L) (prescribedRootElements hR α)) (-1))
    (τ : Representation ℂ (D.preimage (compactCartanIntersection θ B)) V)
    [Representation.IsIrreducible τ]
    (l : Representation.IntertwiningMap τ (δ.comp L)) (hli : Function.Injective l)
    (m : D.preimage B →* D.preimage (compactCartanIntersection θ B))
    (logA : D.preimage B →* Multiplicative A)
    (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : D.preimage B ↦ (logA x).toAdd))
    (hret : ∀ x : D.preimage (compactCartanIntersection θ B), m (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left)) x) = x)
    (hlogM : logA.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_left))) = 1)
    (b : E → D.preimage B) (k : E → D.preimage (cartanFixedSubgroup θ))
    (hb : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EK) ∞ k)
    (hprod : ∀ x, (b x : E) * (k x : E) = x)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let K := cartanFixedSubgroup θ
    let Bhat := D.preimage B
    let Khat := D.preimage K
    let P := normalizedPrincipalSeries 𝓘(ℝ, EE) Bhat Khat m logA τ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, EE) Bhat Khat m logA τ roots ν
    ∃ (μ : Representation ℂ Khat V)
      (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ),
      μ.comp (coveredCartanInclusion hR) = τ ∧ Representation.IsIrreducible μ ∧
      (preimageCover D K).IsGenuine μ ∧
      HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2) ∧
      HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d := by
  intro K Bhat Khat P instP d
  let M := compactCartanIntersection θ B
  obtain ⟨hgτ, heτ⟩ := leviCartan_genuine_and_endpoints_of_embedding
    C D M N F hFz L hL (prescribedRootElements hR) δ hδ hend τ l hli
  have hτ : IsPseudosphericalMType hR τ := ⟨inferInstance, heτ⟩
  let base := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem a))
  have hj : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (D.proj.comp Khat.subtype) := hD.2.comp hK
  obtain ⟨μ, ⟨hμ, hres, hirr, hlevel⟩, _⟩ :=
    existsUnique_pseudospherical_compact_extension_of_irreducible_cartan
      hR hD.1 hj hneg ρ hρ hρi base f hf hdf hcomm τ hτ hCartan
      (inferInstance : Module.Finite ℂ V) (Module.finBasis ℂ V).equivFun hgenM
  have hgμ : (preimageCover D K).IsGenuine μ := by
    intro v
    exact (DFunLike.congr_fun (DFunLike.congr_fun hres (preimageCover D M).z) v).trans (hgτ v)
  have hM : D.preimage M = Bhat ⊓ Khat := by
    change D.preimage (compactCartanIntersection θ B) = _
    rw [compactCartanIntersection_eq]
    rfl
  have hμs := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance μ (LinearEquiv.refl ℂ V)).mp hμ
  obtain ⟨_, _, _, hJ⟩ := normalizedPrincipalSeries_properties_of_cartan_retraction
    Bhat Khat (D.preimage M) hM m logA hm hlog hret hlogM b k hprod hb hk τ μ hμs hres roots ν
  exact ⟨μ, hμ, hres, hirr, hgμ, hlevel, hJ⟩

end Langlands.RealCoveringGroups
