import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.CompactAdjointVariation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCorootTracePositivity
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CompactReflectionPositiveTranslate
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection

/-!
# Positive chamber comparison from the original normalized root family

The original faithful Cartan realization supplies its actual faithful
differential, original adjoint continuity and original root-matrix
transpose relations. The original prescribed compact rotation curves
put every actual quarter reflection in the original compact identity
component. All hypotheses of the compact trace argument are derived
from those same original normalized root data.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## The original real group normalizer of the original Lie subalgebra

N_G(a) is the original subgroup defined by Ad(g)(a) = a. Its closedness
uses the original finite-dimensional subspace and actual adjoint orbit
maps. Its intersection with the original compact subgroup acts on the
same original real Cartan by restriction of the actual adjoint action.
-/

section

open Topology
open scoped ContDiff Manifold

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

end

/-!
## The original compact normalizer gives a positive translate

The original regular centralizer identity supplies nonvanishing on the
actual normalizer orbit. The original faithful trace supplies strict
coroot positivity. The actual represented root reflections and original
compact normalizer then supply the positive translate.
-/

section

open Topology LieAlgebra
open scoped ContDiff Manifold Matrix

attribute [local instance 100] LieRing.ofAssociativeRing


set_option backward.isDefEq.respectTransparency false in
/-- An original nonzero ordinary root cannot vanish on a normalizer
translate of the original element with the prescribed Cartan centralizer.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem root_value_ne_zero_on_regular_normalizer_translate
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L)
    (hab : ∀ X Y : a, ⁅(X : L), (Y : L)⁆ = 0)
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (A : L ≃ₗ⁅ℝ⁆ L) (hA : a.map A.toLieHom = a)
    (α : a →ₗ[ℝ] ℝ) (hα : α ≠ 0) (E : L) (hE : E ≠ 0)
    (hroot : ∀ X : a, ⁅(X : L), E⁆ = α X • E) :
    α ((A.ofSubalgebras a a hA) H) ≠ 0 := by
  intro hz
  have hcentral : ⁅A (H : L), E⁆ = 0 := by
    have h := hroot ((A.ofSubalgebras a a hA) H)
    rw [hz, zero_smul] at h
    change ⁅A (H : L), E⁆ = 0 at h
    exact h
  have hpre : A.symm E ∈ a := (hH _).mp (by
    apply A.injective
    rw [A.toLieHom.map_lie, map_zero]
    change ⁅A (H : L), A (A.symm E)⁆ = 0
    rw [A.apply_symm_apply]
    exact hcentral)
  have hEa : E ∈ a := by
    rw [← hA]
    exact ⟨A.symm E, hpre, A.apply_symm_apply E⟩
  apply hα
  ext X
  have hzero : α X • E = 0 := (hroot X).symm.trans (hab X ⟨E, hEa⟩)
  exact (smul_eq_zero.mp hzero).resolve_right hE

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The original compact normalizer gives a positive translate using the
original trace root data and original represented reflections. Coroot
positivity and orbit regularity are derived conclusions in the proof.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactNormalizer_positive_translate_of_trace_root_data
    {EG G Φ : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (K : Subgroup G) [CompactSpace K]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    (hab : ∀ X Y : a,
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), (Y : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆ = 0)
    (hAd : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      Continuous (fun g : G ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) g X))
    {n : ℕ} (D : GroupLieAlgebra 𝓘(ℝ, EG) G →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hD : Function.Injective D)
    (α : Φ → a →ₗ[ℝ] ℝ)
    (E F : Φ → GroupLieAlgebra 𝓘(ℝ, EG) G) (Hα : Φ → a)
    (hE : ∀ i, E i ≠ 0) (hEF : ∀ i, ⁅E i, F i⁆ = (Hα i : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (htranspose : ∀ i, D (F i) = (D (E i))ᵀ)
    (hroot : ∀ i (X : a),
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), E i⁆ = α i X • E i)
    (r : Φ → K)
    (hreflection : ∀ i (X : a),
      LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) (r i : G)
          (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
        (X : GroupLieAlgebra 𝓘(ℝ, EG) G) - α i X •
          (Hα i : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (H₀ : a) (hpositive : ∀ i, 0 < α i H₀)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a) :
    ∃ u : ↥(K ⊓ realLieSubalgebraNormalizer a),
      ∀ i, 0 < α i (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a u.property.2) H) := by
  let I := 𝓘(ℝ, EG)
  let L := GroupLieAlgebra I G
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ EG)
  let : FiniteDimensional ℝ a := inferInstanceAs (FiniteDimensional ℝ a.toSubmodule)
  let : IsTopologicalAddGroup a := inferInstanceAs (IsTopologicalAddGroup a.toSubmodule)
  let : ContinuousSMul ℝ a := inferInstanceAs (ContinuousSMul ℝ a.toSubmodule)
  let : T2Space a := inferInstanceAs (T2Space a.toSubmodule)
  let N := K ⊓ realLieSubalgebraNormalizer a
  obtain ⟨hN, σ, hσpoint, hσ⟩ := exists_compact_realNormalizer_action K a hAd
  let : CompactSpace N := hN
  obtain ⟨q, _, hq⟩ := exists_positive_coroot_trace_functional D hD a α E F Hα
    hE hEF htranspose hroot H₀ hpositive
  have hrmem (i : Φ) : (r i : G) ∈ realLieSubalgebraNormalizer a := by
    apply (mem_realLieSubalgebraNormalizer_iff a (r i : G)).mpr
    intro X
    rw [hreflection]
    exact a.sub_mem X.property (a.smul_mem _ (Hα i).property)
  let rN (i : Φ) : N := ⟨(r i : G), (r i).property, hrmem i⟩
  have hreflection (i : Φ) (X : a) : σ (rN i) X = X - α i X • Hα i := by
    apply Subtype.ext
    rw [hσpoint]
    exact hreflection i X
  have hregular (u : N) (i : Φ) : α i (σ u H) ≠ 0 := by
    have hα : α i ≠ 0 := by
      intro hz
      have hp := hpositive i
      rw [hz, LinearMap.zero_apply] at hp
      exact (lt_irrefl 0) hp
    have hpoint : σ u H =
        ((LieGroups.lieAdjointEquiv (I := I) (u : G)).ofSubalgebras
          a a u.property.2) H := Subtype.ext (hσpoint u H)
    rw [hpoint]
    exact root_value_ne_zero_on_regular_normalizer_translate a hab H hH
      (LieGroups.lieAdjointEquiv (I := I) (u : G)) u.property.2
      (α i) hα (E i) (hE i) (hroot i)
  obtain ⟨u, hu⟩ := exists_positive_translate_of_compact_reflections
    σ hσ α Hα q hq (fun i ↦ ⟨rN i, hreflection i⟩) H hregular
  refine ⟨u, ?_⟩
  intro i
  have hpoint : σ u H =
      ((LieGroups.lieAdjointEquiv (I := I) (u : G)).ofSubalgebras
        a a u.property.2) H := Subtype.ext (hσpoint u H)
  simpa only [hpoint] using hu i

end

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original normalized root family gives an original compact
identity-component normalizer element sending the original regular
Cartan direction to a direction positive on every selected root.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_compactIdentity_normalizer_positive_translate
    {EG EK G : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [ChartedSpace EK (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)]
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ g, (R (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hi
      (X : GroupLieAlgebra 𝓘(ℝ, EG) G) = -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (hab : ∀ X Y : a,
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), (Y : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → cartanFixedSubgroup θ)
    (hφ : ∀ i : a.root, IsNormalizedRootHom
      (IG := 𝓘(ℝ, EG)) (IC := 𝓘(ℝ, EK)) a (cartanFixedSubgroup θ).subtype
        θ hs hi i (φ i))
    (hrot : ∀ i, IsNormalizedRootRotation
      (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
        (cartanFixedSubgroup θ).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f i) 1 X = φ i (sl2TangentLieEquiv X))
    (positive : Finset a.root) (H₀ : a)
    (hpositive : ∀ i ∈ positive, 0 < i.1 H₀)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a) :
    ∃ u : cartanFixedSubgroup θ,
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      ∃ hmap : a.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).toLieHom = a,
        ∀ i ∈ positive, 0 < i.1
          (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a hmap) H) := by
  let I := 𝓘(ℝ, EG)
  let L := GroupLieAlgebra I G
  let K := cartanFixedSubgroup θ
  let K₀ := Subgroup.connectedComponentOfOne K
  let C := K₀.map K.subtype
  let Φ := {i : a.root // i ∈ positive}
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hRd : Function.Injective (LieGroups.homLieDifferential
      (I := I) (J := 𝓘(ℝ, M)) R) := injective_mfderiv_of_finite_ker R hR
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
    (LieGroups.homLieHom R hR)
  have hD : Function.Injective D :=
    (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp hRd
  have hAd := (continuous_lieAdjoint_and_hasDerivAt_of_injective_differential R hR hRd).1
  have hC : IsCompact (C : Set G) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hrot₀ (i : a.root) : rot i (Real.pi / 2) ∈ connectedComponent (1 : K) := by
    have ht : Real.pi / 2 ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    have h := (hrot i).1.continuous.mapsTo_connectedComponent (0 : ℝ) ht
    simpa only [(hrot i).2.1] using h
  let r (i : Φ) : C :=
    ⟨(rot i.1 (Real.pi / 2) : G), rot i.1 (Real.pi / 2), hrot₀ i.1, rfl⟩
  let α (i : Φ) : a →ₗ[ℝ] ℝ := i.1.1
  let E (i : Φ) : L := φ i.1 sl2E
  let F (i : Φ) : L := φ i.1 sl2F
  let Hα (i : Φ) : a := ⟨φ i.1 sl2H, (hφ i.1).2.2.1⟩
  have hE (i : Φ) : E i ≠ 0 := (sl2Hom_imageTriple (φ i.1) (hφ i.1).2.1).e_ne_zero
  have hEF (i : Φ) : ⁅E i, F i⁆ = (Hα i : L) := by
    change ⁅φ i.1 sl2E, φ i.1 sl2F⁆ = φ i.1 sl2H
    rw [← (φ i.1).map_lie, sl2_isSl2Triple.lie_e_f]
  have htranspose (i : Φ) : D (F i) = (D (E i))ᵀ :=
    matrixLieDifferential_normalized_root_pair θ hs hi R hR hRθ (φ i.1)
      (hφ i.1).2.2.2.2.2
  have hroot (i : Φ) (X : a) : ⁅(X : L), E i⁆ = α i X • E i :=
    (mem_weightSpace (M := L) _ _).mp (hφ i.1).2.2.2.1 X
  have hreflection (i : Φ) (X : a) :
      LieGroups.lieAdjoint (I := I) (r i : G) (X : L) =
        (X : L) - α i X • (Hα i : L) :=
    normalizedQuarterRotation_lieAdjoint_cartan_of_faithful R hR hRi ha
      (hφ i.1) (hrot i.1) (f i.1) (hf i.1) (hdf i.1) X
  obtain ⟨uN, huN⟩ := exists_compactNormalizer_positive_translate_of_trace_root_data
    C a hab hAd D hD α E F Hα hE hEF htranspose hroot r hreflection
      H₀ (fun i ↦ hpositive i.1 i.2) H hH
  obtain ⟨u, hu, hueq⟩ := uN.property.1
  have huval : (u : G) = (uN : G) := hueq
  have hmap : a.map (LieGroups.lieAdjointEquiv (I := I) (u : G)).toLieHom = a := by
    rw [huval]
    exact uN.property.2
  refine ⟨u, hu, hmap, ?_⟩
  intro i hi
  have hp := huN ⟨i, hi⟩
  simp only [α, ← huval] at hp
  change 0 < i.1
    (((LieGroups.lieAdjointEquiv (I := I) (u : G)).ofSubalgebras a a hmap) H) at hp
  exact hp

end Langlands.RealCoveringGroups
