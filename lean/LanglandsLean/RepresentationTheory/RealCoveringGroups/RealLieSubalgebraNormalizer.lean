import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The original real group normalizer of the original Lie subalgebra

N_G(a) is the original subgroup defined by Ad(g)(a) = a. Its closedness
uses the original finite-dimensional subspace and actual adjoint orbit
maps. Its intersection with the original compact subgroup acts on the
same original real Cartan by restriction of the actual adjoint action.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance realLieNormalizerRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG G : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]

local notation "IG" => 𝓘(ℝ, EG)
local notation "L" => GroupLieAlgebra IG G

private theorem real_map_eq_iff_mem (a : LieSubalgebra ℝ L) (A : L ≃ₗ⁅ℝ⁆ L) :
    a.map A.toLieHom = a ↔ ∀ X, A X ∈ a ↔ X ∈ a := by
  constructor
  · intro h X
    constructor
    · intro hX
      obtain ⟨Y, hY, hYX⟩ : A X ∈ a.map A.toLieHom := h.symm ▸ hX
      exact A.injective hYX ▸ hY
    · intro hX
      exact h ▸ (show A X ∈ a.map A.toLieHom from ⟨X, hX, rfl⟩)
  · intro h
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (h Y).mpr hY
    · intro hX
      exact ⟨A.symm X, (h (A.symm X)).mp (by rwa [A.apply_symm_apply]),
        A.apply_symm_apply X⟩

/-- The real group normalizer of the original Lie subalgebra is the
original subgroup defined literally by Ad(g)(a) = a.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
def realLieSubalgebraNormalizer (a : LieSubalgebra ℝ L) : Subgroup G where
  carrier := {g | a.map (LieGroups.lieAdjointEquiv (I := IG) g).toLieHom = a}
  one_mem' := by
    apply (real_map_eq_iff_mem a _).mpr
    intro X
    rw [LieGroups.lieAdjointEquiv_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    apply (real_map_eq_iff_mem a _).mpr
    intro X
    rw [LieGroups.lieAdjointEquiv_mul]
    change LieGroups.lieAdjointEquiv (I := IG) g
      (LieGroups.lieAdjointEquiv (I := IG) h X) ∈ a ↔ X ∈ a
    rw [(real_map_eq_iff_mem a _).mp hg, (real_map_eq_iff_mem a _).mp hh]
  inv_mem' := by
    intro g hg
    apply (real_map_eq_iff_mem a _).mpr
    intro X
    rw [LieGroups.lieAdjointEquiv_inv]
    have h := (real_map_eq_iff_mem a _).mp hg
      ((LieGroups.lieAdjointEquiv (I := IG) g).symm X)
    rw [LieEquiv.apply_symm_apply] at h
    exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Forward invariance of the original finite-dimensional Cartan under
the actual adjoint equivalence already gives equality of its image.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem mem_realLieSubalgebraNormalizer_iff (a : LieSubalgebra ℝ L) (g : G) :
    g ∈ realLieSubalgebraNormalizer a ↔
      ∀ X : a, LieGroups.lieAdjoint (I := IG) g (X : L) ∈ a := by
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ EG)
  let A := LieGroups.lieAdjointEquiv (I := IG) g
  constructor
  · intro hg X
    exact ((real_map_eq_iff_mem a A).mp hg (X : L)).mpr X.property
  · intro h
    have hle : a.toSubmodule.map A.toLinearMap ≤ a.toSubmodule := by
      rintro _ ⟨X, hX, rfl⟩
      exact h ⟨X, hX⟩
    have heq : a.toSubmodule.map A.toLinearMap = a.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le hle
        (LinearEquiv.finrank_map_eq A.toLinearEquiv a.toSubmodule).ge
    ext X
    exact show X ∈ a.toSubmodule.map A.toLinearMap ↔ X ∈ a.toSubmodule from
      (SetLike.ext_iff.mp heq) X

set_option backward.isDefEq.respectTransparency false in
/-- The original real group normalizer is closed under continuity of
the actual original adjoint orbit maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isClosed_realLieSubalgebraNormalizer
    (a : LieSubalgebra ℝ L)
    (hAd : ∀ X : L, Continuous (fun g : G ↦ LieGroups.lieAdjoint (I := IG) g X)) :
    IsClosed (realLieSubalgebraNormalizer a : Set G) := by
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ EG)
  have ha : IsClosed (a : Set L) := a.toSubmodule.closed_of_finiteDimensional
  have heq : (realLieSubalgebraNormalizer a : Set G) =
      ⋂ X : a, (fun g : G ↦ LieGroups.lieAdjoint (I := IG) g (X : L)) ⁻¹' (a : Set L) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact mem_realLieSubalgebraNormalizer_iff a g
  rw [heq]
  exact isClosed_iInter (fun X : a ↦ ha.preimage (hAd X))

set_option backward.isDefEq.respectTransparency false in
/-- The original compact real normalizer acts continuously on the
original real Cartan by the same actual adjoint maps.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compact_realNormalizer_action
    (K : Subgroup G) [CompactSpace K] (a : LieSubalgebra ℝ L)
    (hAd : ∀ X : L, Continuous (fun g : G ↦ LieGroups.lieAdjoint (I := IG) g X)) :
    let N := K ⊓ realLieSubalgebraNormalizer a
    CompactSpace N ∧ ∃ σ : N →* (a ≃ₗ[ℝ] a),
      (∀ n X, (σ n X : L) = LieGroups.lieAdjoint (I := IG) (n : G) (X : L)) ∧
      ∀ X : a, Continuous (fun n : N ↦ σ n X) := by
  let N := K ⊓ realLieSubalgebraNormalizer a
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hN : IsCompact (N : Set G) :=
    hK.inter_right (isClosed_realLieSubalgebraNormalizer a hAd)
  have hc : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let σ : N →* (a ≃ₗ[ℝ] a) := {
    toFun := fun n ↦ ((LieGroups.lieAdjointEquiv (I := IG) (n : G)).ofSubalgebras
      a a n.property.2).toLinearEquiv
    map_one' := by
      ext X
      exact congrArg (fun f ↦ f (X : L)) (LieGroups.lieAdjoint_one (I := IG))
    map_mul' := fun n m ↦ by
      ext X
      exact congrArg (fun f ↦ f (X : L))
        (LieGroups.lieAdjoint_mul (I := IG) (n : G) (m : G)) }
  refine ⟨hc, σ, fun _ _ ↦ rfl, ?_⟩
  intro X
  exact ((hAd (X : L)).comp continuous_subtype_val).subtype_mk _

end Langlands.RealCoveringGroups
