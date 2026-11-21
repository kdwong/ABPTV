import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes

/-!
# An obstruction to surjectivity of pseudospherical central restriction

An involutive prescribed root endpoint with nonidentity central projection
gives a genuine character of the global covering center that cannot occur
as the central restriction of a pseudospherical type.
-/

open LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [PreconnectedSpace E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B K M : Subgroup G}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → C.preimage K}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B K M θ hθ hθi a φ γ)

open scoped IsMulCommutative MonoidAlgebra in
/-- A prescribed involutive endpoint with nonidentity central projection
excludes a genuine character of the global center from the restrictions
of all pseudospherical types.

Blueprint: unitary_shimura.pseudospherical_class_count
-/
theorem exists_genuine_global_character_excluded_by_root_endpoint [Finite (C.preimage M)]
    (hEM : Subgroup.center E ≤ C.preimage M) (α : a.root)
    (hsq : prescribedRootElements hR α ^ 2 = 1)
    (hcentral : C.proj (prescribedRootElements hR α) ∈ Subgroup.center G)
    (hne : C.proj (prescribedRootElements hR α) ≠ 1) :
    ∃ χ : Subgroup.center E →* ℂˣ, (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1 ∧
      ∀ π : FDRep ℂ (C.preimage M), IsPseudosphericalMType hR π.ρ →
        ¬ (∀ (x : Subgroup.center E) (v : π),
          π.ρ (Subgroup.inclusion hEM x) v = (χ x : ℂ) • v) := by
  let ε : Subgroup.center E := ⟨C.z, z_mem_center C⟩
  let m : Subgroup.center E := ⟨prescribedRootElements hR α, by
    rw [center_eq_preimage_center_of_preconnected C]
    exact hcentral⟩
  let : Finite (Subgroup.center E) :=
    Finite.of_injective (Subgroup.inclusion hEM) (Subgroup.inclusion_injective hEM)
  have hεsq : ε ^ 2 = 1 := by
    apply Subtype.ext
    change C.z ^ 2 = 1
    rw [pow_two, C.z_mul_z]
  have hmsq : m ^ 2 = 1 := by
    apply Subtype.ext
    exact congrArg (fun x : C.preimage M ↦ (x : E)) hsq
  have hm₁ : m ≠ 1 := fun h ↦ hne (by
    change C.proj (m : E) = 1
    rw [h]
    exact C.proj.map_one)
  obtain ⟨χ, hχε, hχm⟩ := exists_character_neg_one_on_involutions
    ε m hεsq hmsq (fun h ↦ C.z_ne_one (congrArg Subtype.val h)) hm₁
  refine ⟨χ, hχε, ?_⟩
  intro π hπ hχ
  let ρ : Representation ℂ (C.preimage M) π := π.ρ
  let : Representation.IsIrreducible ρ := hπ.1
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[C.preimage M] ρ.asModule
  have : Nontrivial π := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  apply hπ.2 α
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨(Module.End.mem_eigenspace_iff).mpr ?_, hv⟩
  change π.ρ (Subgroup.inclusion hEM m) v = (-1 : ℂ) • v
  rw [hχ, hχm]

end Langlands.RealCoveringGroups
