import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSpan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRotationDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes

/-!
# Generation of the compact covering subgroup by the normalized rotations

The actual differential of the projection identifies the span of the compact
root tangents with the fixed Lie subalgebra of the ambient Cartan involution.
The corresponding rotations generate the identity component.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi
    (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))

include hp hi ha in
/-- The actual compact root tangents span the Lie algebra of the compact
covering subgroup.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem span_compactRootVectors_eq_top :
    Submodule.span ℝ (Set.range (compactRootVectors hR)) = ⊤ := by
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d : GroupLieAlgebra IK K̃[C, θ] →ₗ[ℝ] GroupLieAlgebra IG G :=
    (mfderiv IK IG i (1 : K̃[C, θ])).toLinearMap
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  have hproj (α : a.root) : d (compactRootVectors hR α) = normalizedRootGenerator (φ α) :=
    ((hR.2.2.2.2.2 α).2.1).mfderiv_rootCompactGenerator hi
  let : IsTriangularizable ℝ a (GroupLieAlgebra IG G) := hR.2.2.2.2.1
  have hspan := span_normalizedRootGenerators_eq_fixed a (mulAutDifferential θ hθ hθi)
    ha φ (fun α ↦ (hR.2.2.2.2.2 α).1.2.1) (fun α ↦ (hR.2.2.2.2.2 α).1.2.2.2.1)
    (fun α ↦ (hR.2.2.2.2.2 α).1.2.2.2.2.2)
  have hRange : d.range = (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  apply Submodule.map_injective_of_injective hdi
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, hRange]
  simpa only [show d ∘ compactRootVectors hR = fun α ↦ normalizedRootGenerator (φ α) from
    funext hproj] using hspan

include hR hp hi ha in
/-- The actual normalized rotations generate the identity component of the
compact covering subgroup.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem closure_compactRootRotations_eq_connectedComponentOfOne [IsTopologicalGroup E] :
    Subgroup.closure (Set.range fun p : a.root × ℝ ↦ γ p.1 p.2) =
      Subgroup.connectedComponentOfOne K̃[C, θ] :=
  closure_curves_eq_connectedComponentOfOne γ (fun α ↦ (hR.2.2.2.2.2 α).2.1.1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1) (span_compactRootVectors_eq_top hR hp hi ha)

include hR in
/-- The inclusion of the covered finite Cartan in the covered compact subgroup.

Blueprint: unitary_shimura.compact_rotation_generation
-/
def coveredCartanInclusion : C.preimage M →* K̃[C, θ] :=
  Subgroup.inclusion (by
    intro x hx
    have hM : C.proj x ∈ M := hx
    rw [hR.2.1] at hM
    exact hM.2)

omit [BoundarylessManifold IG G] [T2Space G] [T2Space E] [FiniteDimensional ℝ EK]
  [BoundarylessManifold IK K̃[C, θ]] [HasCentralRadical ℝ (GroupLieAlgebra IG G)] in
private theorem coveredCartanInclusion_prescribedRootElements (α : a.root) :
    coveredCartanInclusion hR (prescribedRootElements hR α) = γ α Real.pi :=
  Subtype.ext rfl

variable [IsTopologicalGroup E] [PreconnectedSpace K̃[C, θ]]

include hR hp hi ha in
private theorem closure_compactRootRotations_eq_top :
    Subgroup.closure (Set.range fun p : a.root × ℝ ↦ γ p.1 p.2) = ⊤ := by
  rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hi ha]
  apply SetLike.coe_injective
  exact PreconnectedSpace.connectedComponent_eq_univ _

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (hV : Module.Finite ℂ V)
  (hperiod : ∀ α, γ α (4 * Real.pi) = 1)

include hp hi ha hperiod in
/-- For the given normalized family on a connected compact cover, two smooth
pseudospherical actions on the same space coincide if their restrictions
to the covered finite Cartan coincide.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem eq_of_pseudospherical_compact_restriction_eq
    (ρ σ : Representation ℂ K̃[C, θ] V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := IK) hV σ)
    (hρlevel : HasRepresentationLevelAtMost hV ρ hρ (compactRootVectors hR) (1 / 2))
    (hσlevel : HasRepresentationLevelAtMost hV σ hσ (compactRootVectors hR) (1 / 2))
    (he : ρ.comp (coveredCartanInclusion hR) = σ.comp (coveredCartanInclusion hR)) :
    ρ = σ := by
  have hends (α : a.root) : ρ (γ α Real.pi) = σ (γ α Real.pi) := by
    have h := DFunLike.congr_fun he (prescribedRootElements hR α)
    change ρ (coveredCartanInclusion hR (prescribedRootElements hR α)) =
      σ (coveredCartanInclusion hR (prescribedRootElements hR α)) at h
    rwa [coveredCartanInclusion_prescribedRootElements] at h
  have h := eqOn_subgroup_closure_of_pseudospherical_rotation_endpoints hV ρ σ hρ hσ γ
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.1) (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.2.1) hperiod hρlevel.2 hσlevel.2 hends
  rw [closure_compactRootRotations_eq_top hR hp hi ha] at h
  exact DFunLike.ext _ _ (fun x ↦ h (Subgroup.mem_top x))

include hp hi ha hperiod in
/-- Restriction of a smooth irreducible pseudospherical compact
representation to the covered finite Cartan is irreducible and
pseudospherical for the actual prescribed root elements.

Blueprint: unitary_shimura.compact_rotation_generation
-/
theorem isPseudosphericalMType_comp_coveredCartanInclusion
    (ρ : Representation ℂ K̃[C, θ] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ)
    (hlevel : HasRepresentationLevelAtMost hV ρ hρ (compactRootVectors hR) (1 / 2)) :
    IsPseudosphericalMType hR (ρ.comp (coveredCartanInclusion hR)) := by
  refine ⟨isIrreducible_comp_of_pseudospherical_rotations hV ρ hρ γ
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.1) (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1)
    (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.2.1) hperiod hlevel.2
    (closure_compactRootRotations_eq_top hR hp hi ha) (coveredCartanInclusion hR)
    (fun α ↦ ⟨prescribedRootElements hR α, coveredCartanInclusion_prescribedRootElements hR α⟩),
    ?_⟩
  intro α
  change ¬ Module.End.HasEigenvalue
    (ρ (coveredCartanInclusion hR (prescribedRootElements hR α))) (-1 : ℂ)
  rw [coveredCartanInclusion_prescribedRootElements]
  exact not_hasEigenvalue_neg_one_of_pseudospherical_rotation hV ρ hρ (γ α)
    (hR.2.2.2.2.2 α).2.1.1 (hR.2.2.2.2.2 α).2.1.2.1 (hR.2.2.2.2.2 α).2.1.2.2.1
    (hperiod α) (hlevel.2 α)

end Langlands.RealCoveringGroups
