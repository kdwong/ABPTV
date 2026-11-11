import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteRepresentationUnits

/-!
# Normalized rotations in the integrated graph

The inverse identity differential of the first projection determines the
lifted rotation generators. The quarter-rotation comparison gives the endpoint
action, and equality in both projections gives the period in the graph itself.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance integratedRotationsMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance integratedRotationsAmbientFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

local instance integratedRotationsCompactComplete : CompleteSpace EK :=
  FiniteDimensional.complete ℝ EK

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {V F : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance integratedRotationsRealEndAlgebra : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

local instance integratedRotationsSpaceComplete : CompleteSpace F := FiniteDimensional.complete ℂ F

local instance integratedRotationsEndFinite : FiniteDimensional ℝ (F →L[ℂ] F) :=
  FiniteDimensional.trans ℝ ℂ (F →L[ℂ] F)

set_option maxHeartbeats 1500000 in
/-- The connected graph integration of a prescribed infinitesimal action has
smooth lifts of the normalized rotations with the given endpoint action and
level at every root. The lifted rotations themselves have period four pi.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem exists_integrated_normalized_pseudospherical_rotations
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
      C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    (hp : IsCoveringMap (C.proj : E → G))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (b : (IsKilling.rootSystem a).Base)
    (hV : Module.Finite ℂ V) (e : V ≃ₗ[ℂ] F)
    (δ : Representation ℂ (C.preimage M) V) (hg : (preimageCover C M).IsGenuine δ)
    (hps : IsPseudosphericalMType hR δ)
    (D : GroupLieAlgebra IK K̃[C, θ] →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hsimple : ∀ α ∈ b.support,
      D (compactRootVectors hR α) = pseudosphericalEndpointOperator δ (prescribedRootElements hR α)) :
    let d := LieGroups.unitsLieAlgebraEquiv.symm.toLieHom.comp
      (complexContinuousEndLieEquiv.symm.toLieHom.comp
        (((e.conjAlgEquiv ℂ).restrictScalars ℝ).toLieEquiv.toLieHom.comp D))
    ∃ S : LieGroups.LieHomomorphismGraphIntegration d,
      let IU := 𝓘(ℝ, LieGroups.lieSubalgebraModelSubmodule (LieGroups.lieHomomorphismGraph d))
      ∃ (μ : Representation ℂ S.Carrier V) (hμ : IsSmoothFiniteRepresentation (I := IU) hV μ)
        (η : a.root → ℝ → S.Carrier) (h₀ : ∀ α, η α 0 = 1),
        IsCoveringMap (S.sourceHom : S.Carrier → K̃[C, θ]) ∧
        (∀ x v, e (μ x v) = (S.targetHom x : F →L[ℂ] F) (e v)) ∧
        (∀ X, finiteRepresentationDifferential hV μ hμ X =
          D (LieGroups.homLieDifferential (I := IU) (J := IK) S.sourceHom X)) ∧
        ∀ α, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (η α) ∧
          (∀ s t, η α (s + t) = η α s * η α t) ∧
          (∀ t, S.sourceHom (η α t) = γ α t) ∧
          LieGroups.homLieDifferential (I := IU) (J := IK) S.sourceHom
            (rootCompactGenerator (I := IU) (η α) (h₀ α)) = compactRootVectors hR α ∧
          finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := IU) (η α) (h₀ α)) =
            pseudosphericalEndpointOperator δ (prescribedRootElements hR α) ∧
          μ (η α Real.pi) = δ (prescribedRootElements hR α) ∧
          (∀ w : ℂ, (imaginaryFiniteRepresentationDifferential hV μ hμ
            (rootCompactGenerator (I := IU) (η α) (h₀ α))).HasEigenvalue w → ‖w‖ ≤ 1 / 2) ∧
          η α (4 * Real.pi) = 1 := by
  intro d
  obtain ⟨S, μ, hμ, hcover, hact, hdiff⟩ :=
    exists_smoothFiniteRepresentation_on_graph (I := IK) hV e D
  refine ⟨S, ?_⟩
  intro IU
  let dq := LinearEquiv.ofBijective
    (LieGroups.homLieDifferential (I := IU) (J := IK) S.sourceHom).toLinearMap
    S.sourceDifferential_bijective
  let X (α : a.root) := dq.symm (compactRootVectors hR α)
  let η (α : a.root) (t : ℝ) := lieGroupExp (I := IU) (t • X α)
  have hη (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IU ∞ (η α) := contMDiff_lieGroupExp_smul _
  have h₀ (α : a.root) : η α 0 = 1 := by
    change lieGroupExp (I := IU) ((0 : ℝ) • X α) = 1
    rw [zero_smul, lieGroupExp_zero]
  have hadd (α : a.root) (s t : ℝ) : η α (s + t) = η α s * η α t :=
    lieGroupExp_smul_add _ s t
  have hX (α : a.root) : LieGroups.homLieDifferential (I := IU) (J := IK) S.sourceHom (X α) =
      compactRootVectors hR α := dq.apply_symm_apply _
  have hgen (α : a.root) : rootCompactGenerator (I := IU) (η α) (h₀ α) = X α := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact mfderiv_lieGroupExp_smul_zero _
  have hproj (α : a.root) (t : ℝ) : S.sourceHom (η α t) = γ α t := by
    have hr := (hR.2.2.2.2.2 α).2.1
    change S.sourceHom (lieGroupExp (I := IU) (t • X α)) = γ α t
    rw [lieGroupExp_naturality S.sourceHom S.contMDiff_sourceHom]
    change lieGroupExp (I := IK)
      (LieGroups.homLieDifferential (I := IU) (J := IK) S.sourceHom (t • X α)) = _
    rw [map_smul, hX, compactRootVectors, rootCompactGenerator_eq_mfderiv]
    exact (oneParameter_eq_lieGroupExp hr.1 hr.2.1 hr.2.2.1 t).symm
  let : IsTopologicalGroup S.Carrier := topologicalGroup_of_lieGroup (I := IU) (n := ∞)
  have hagree := normalized_pseudospherical_rotation_agreement_of_simple_roots
    hR f hf hdf hp ha ρ hρ hρi hAcomm b hV μ hμ S.sourceHom hcover
    η hη h₀ hadd hproj δ hg hps (fun α hα ↦ by
      rw [hgen, hdiff, hX]
      exact hsimple α hα)
  refine ⟨μ, hμ, η, h₀, hcover, hact, hdiff, fun α ↦ ?_⟩
  obtain ⟨hdα, hπ, hlev⟩ := hagree α
  refine ⟨hη α, hadd α, hproj α, (congrArg _ (hgen α)).trans (hX α), hdα, hπ, hlev, ?_⟩
  have hm : prescribedRootElements hR α ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    rcases prescribedRootElements_sq_eq_one_or_kernel hR α (f α) (hf α) (hdf α) with h | h
    · rw [h, one_pow]
    · rw [h, pow_two, (preimageCover C M).z_mul_z]
  have hpow : η α (4 * Real.pi) = η α Real.pi ^ 4 := by
    rw [show 4 * Real.pi = (Real.pi + Real.pi) + (Real.pi + Real.pi) by ring]
    simp only [hadd, pow_succ, pow_zero, one_mul, mul_assoc]
  have hbase : S.sourceHom (η α Real.pi) = coveredCartanInclusion hR (prescribedRootElements hR α) :=
    (hproj α Real.pi).trans (Subtype.ext rfl)
  have hq₁ : S.sourceHom (η α (4 * Real.pi)) = S.sourceHom 1 := by
    rw [hpow, map_pow, hbase, ← map_pow, hm, map_one, map_one]
  have hμ₁ : μ (η α (4 * Real.pi)) = μ 1 := by
    rw [hpow, map_pow, hπ, ← map_pow, hm, map_one, map_one]
  have ht₁ : S.targetHom (η α (4 * Real.pi)) = S.targetHom 1 := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← hact, ← hact, hμ₁]
  exact S.presentation.injective (Prod.ext hq₁ ht₁)

end Langlands.RealCoveringGroups
