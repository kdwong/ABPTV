import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import RealCoveringGroup.Representations.Genuine
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Topological and smooth central double covers

The home node is `unitary_shimura.central_double_cover_definition`, in
`RepresentationTheory.RealCoveringGroups`. The cover is always Ma's existing
`AlgebraicDoubleCover`; the additional predicates concern its actual
projection. The subgroup restriction is a value of that same existing
structure, with its original distinguished kernel element.
-/

namespace Langlands.RealCoveringGroups

variable {G E : Type*} [Group G] [Group E]

/-- The restriction of an algebraic central double cover over a subgroup,
with the original projection and distinguished kernel element.

Blueprint: unitary_shimura.central_double_cover_definition
-/
def preimageCover (C : RealCoveringGroup.AlgebraicDoubleCover G E) (H : Subgroup G) :
    RealCoveringGroup.AlgebraicDoubleCover H (C.preimage H) where
  proj := C.proj.subgroupComap H
  z := ⟨C.z, by change C.proj C.z ∈ H; rw [C.proj_z]; exact H.one_mem⟩
  z_ne_one := by
    intro h
    exact C.z_ne_one (congrArg (fun x : C.preimage H ↦ (x : E)) h)
  z_mul_z := Subtype.ext C.z_mul_z
  z_central := fun x ↦ Subtype.ext (C.z_central x)
  surjective := preimage_proj_surjective C H
  kernel_iff := by
    intro x
    constructor
    · intro hx
      have hp : C.proj (x : E) = 1 := congrArg (fun y : H ↦ (y : G)) hx
      rcases (C.kernel_iff (x : E)).mp hp with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · intro hx
      apply Subtype.ext
      change C.proj (x : E) = 1
      apply (C.kernel_iff (x : E)).mpr
      rcases hx with h | h
      · exact Or.inl (congrArg (fun y : C.preimage H ↦ (y : E)) h)
      · exact Or.inr (congrArg (fun y : C.preimage H ↦ (y : E)) h)

/-- The subgroup cover has exactly the existing restricted projection.

Blueprint: unitary_shimura.central_double_cover_definition
-/
@[simp] theorem preimageCover_proj (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (H : Subgroup G) : (preimageCover C H).proj = C.proj.subgroupComap H := rfl

/-- The subgroup cover's distinguished element is the original kernel element.

Blueprint: unitary_shimura.central_double_cover_definition
-/
@[simp] theorem preimageCover_z (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (H : Subgroup G) : ((preimageCover C H).z : E) = C.z := rfl

/-- Genuineness for the restricted cover uses the original distinguished
kernel element on the existing inverse-image subgroup.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem preimageCover_isGenuine_iff (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (H : Subgroup G) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage H) V) :
    (preimageCover C H).IsGenuine ρ ↔
      ∀ v : V, ρ ⟨C.z, by change C.proj C.z ∈ H; rw [C.proj_z]; exact H.one_mem⟩ v = -v :=
  Iff.rfl

/-- A topological central double cover is the given algebraic central
extension whose actual projection is a covering map.

Blueprint: unitary_shimura.central_double_cover_definition
-/
def IsTopologicalDoubleCover [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup G] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) : Prop :=
  IsCoveringMap (C.proj : E → G)

/-- The restriction of a topological central double cover over any subgroup
is a topological central double cover for the inherited topologies.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem IsTopologicalDoubleCover.preimageCover
    [TopologicalSpace G] [TopologicalSpace E]
    [IsTopologicalGroup G] [IsTopologicalGroup E]
    {C : RealCoveringGroup.AlgebraicDoubleCover G E}
    (hC : IsTopologicalDoubleCover C) (H : Subgroup G) :
    IsTopologicalDoubleCover (preimageCover C H) :=
  preimage_proj_isCoveringMap C H hC

section Smooth

open scoped Manifold ContDiff

variable {EG HG EE HE : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {IG : ModelWithCorners ℝ EG HG} {IE : ModelWithCorners ℝ EE HE}
  [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace E] [ChartedSpace HE E]
  [IsTopologicalGroup G] [IsTopologicalGroup E]

/-- A smooth central double cover of supplied finite-dimensional real Lie
groups has a covering projection which is itself smooth.

Blueprint: unitary_shimura.central_double_cover_definition
-/
def IsLieGroupDoubleCover [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EE]
    [LieGroup IG ∞ G] [LieGroup IE ∞ E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) : Prop :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  letI : IsTopologicalGroup E := topologicalGroup_of_lieGroup IE ∞
  IsTopologicalDoubleCover C ∧ ContMDiff IE IG ∞ C.proj

/-- A smooth central double cover has the required topological covering property.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem IsLieGroupDoubleCover.isTopologicalDoubleCover
    [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EE]
    [LieGroup IG ∞ G] [LieGroup IE ∞ E]
    {C : RealCoveringGroup.AlgebraicDoubleCover G E}
    (hC : IsLieGroupDoubleCover (IG := IG) (IE := IE) C) :
    IsTopologicalDoubleCover C := hC.1

/-- A connected smooth central double cover is a smooth central double
cover whose original total group is connected. Existence and uniqueness
of such a cover are separate assertions.

Blueprint: unitary_shimura.notation
-/
def IsConnectedLieGroupDoubleCover
    [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EE]
    [LieGroup IG ∞ G] [LieGroup IE ∞ E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) : Prop :=
  IsLieGroupDoubleCover (IG := IG) (IE := IE) C ∧ ConnectedSpace E

end Smooth

end Langlands.RealCoveringGroups
