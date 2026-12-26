import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance

/-!
# Infinitesimal extension for the prescribed normalized rotations

The square and signed conjugation laws here concern the actual endpoints
of the normalized rotations in the inverse-image Cartan subgroup.
-/

noncomputable section

open scoped ContDiff Manifold
open LieAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B K M : Subgroup G}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → C.preimage K}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local instance : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

omit [CompleteSpace EK] [IsTopologicalGroup E] in
/-- The square of an original Cartan endpoint belongs to the kernel of the
double cover, by the period of the projected matrix rotation.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem prescribedRootElements_sq_eq_one_or_kernel
    (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA) C B K M θ hθ hθi a φ γ)
    (α : a.root) (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ f)
    (hdf : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG f 1 X = φ α (sl2TangentLieEquiv X)) :
    prescribedRootElements hR α ^ 2 = 1 ∨
      prescribedRootElements hR α ^ 2 = (preimageCover C M).z := by
  apply ((preimageCover C M).kernel_iff (prescribedRootElements hR α ^ 2)).mp
  apply Subtype.ext
  change C.proj ((γ α Real.pi : E) ^ 2) = 1
  rw [map_pow]
  change (C.proj.comp (C.preimage K).subtype (γ α Real.pi)) ^ 2 = 1
  have h := (hR.2.2.2.2.2 α).2.1.project_pi_eq_map_neg_one
    (hR.2.2.2.2.2 α).1.1 f hf hdf
  rw [h, ← map_pow, neg_one_sq, map_one]

end Langlands.RealCoveringGroups
