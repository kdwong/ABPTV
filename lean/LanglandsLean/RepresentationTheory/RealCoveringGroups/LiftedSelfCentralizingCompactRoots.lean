import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelfCentralizingCompactRoots

/-! # A self-centralizing span on the compact covering group -/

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

local instance liftedRootCentralizerMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance liftedRootCentralizerAmbientFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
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
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The tangents of a finite family of pairwise strongly orthogonal
rotations span their common centralizer in the actual compact covering
Lie algebra.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_selfCentralizing_compactRootVectors_of_stronglyOrthogonal_roots :
    letI : IsTriangularizable ℝ a (GroupLieAlgebra IG G) := hR.2.2.2.2.1
    ∃ S : Finset a.root, (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      ∀ X : GroupLieAlgebra IK K̃[C, θ], (∀ j ∈ S, ⁅compactRootVectors hR j, X⁆ = 0) ↔
        X ∈ Submodule.span ℝ (compactRootVectors hR '' (↑S : Set a.root)) := by
  classical
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  let z := compactRootVectors hR
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  have hZ (j : a.root) : d (z j) = Z j :=
    (hR.2.2.2.2.2 j).2.1.mfderiv_rootCompactGenerator hi
  let ϑ := mulAutDifferential θ hθ hθi
  have hRange : d.toLinearMap.range = (fixedLieSubalgebra ϑ).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  let : IsTriangularizable ℝ a (GroupLieAlgebra IG G) := hR.2.2.2.2.1
  have hφ (j : a.root) := (hR.2.2.2.2.2 j).1
  obtain ⟨S, hs, hcentral⟩ := exists_selfCentralizing_span_of_stronglyOrthogonal_roots
    a ϑ ha φ (fun j ↦ (hφ j).2.1) (fun j ↦ (hφ j).2.2.2.1) (fun j ↦ (hφ j).2.2.2.2.2)
  refine ⟨S, hs, fun X ↦ ?_⟩
  have hX : d X ∈ fixedLieSubalgebra ϑ := by
    change d X ∈ (fixedLieSubalgebra ϑ).toSubmodule
    rw [← hRange]
    exact ⟨X, rfl⟩
  have hComm : (∀ j ∈ S, ⁅z j, X⁆ = 0) ↔ (∀ j ∈ S, ⁅Z j, d X⁆ = 0) := by
    constructor
    · intro H j hj
      simpa only [d.map_lie, map_zero, hZ] using congrArg d (H j hj)
    · intro H j hj
      apply hdi
      simpa only [d.map_lie, map_zero, hZ] using H j hj
  have hmap : (Submodule.span ℝ (z '' (↑S : Set a.root))).map d.toLinearMap =
      Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [Submodule.map_span, Set.image_image]
    exact congrArg (fun F : a.root → GroupLieAlgebra IG G ↦
      Submodule.span ℝ (F '' (↑S : Set a.root))) (funext hZ)
  have hspan : X ∈ Submodule.span ℝ (z '' (↑S : Set a.root)) ↔
      d X ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [← hmap]
    constructor
    · exact fun hx ↦ ⟨X, hx, rfl⟩
    · rintro ⟨Y, hy, heq⟩
      exact hdi heq ▸ hy
  exact hComm.trans ((hcentral ⟨d X, hX⟩).trans hspan.symm)

variable [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

include hp hi ha in
open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- If the projected adjoint action on the compact root generators has signs
given by an additive subgroup of the dual Cartan, the fixed compact
Lie algebra on the cover has a self-centralizing span of tangents of
pairwise strongly orthogonal roots.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem exists_selfCentralizing_compactRootVectors_of_cartan_sign
    (m : K̃[C, θ]) (U : AddSubgroup (Module.Dual ℝ a))
    (hU : ∀ j : a.root,
      LieGroups.lieAdjoint (I := IG) (C.proj (m : E)) (normalizedRootGenerator (φ j)) =
        if (IsKilling.rootSystem a).root j ∈ U then normalizedRootGenerator (φ j)
        else -normalizedRootGenerator (φ j)) :
    ∃ S : Finset a.root, (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (∀ j ∈ S, LieGroups.lieAdjoint (I := IK) m (compactRootVectors hR j) =
        compactRootVectors hR j) ∧
      ∀ X : GroupLieAlgebra IK K̃[C, θ], LieGroups.lieAdjoint (I := IK) m X = X →
        ((∀ j ∈ S, ⁅compactRootVectors hR j, X⁆ = 0) ↔
          X ∈ Submodule.span ℝ (compactRootVectors hR '' (↑S : Set a.root))) := by
  classical
  let P := IsKilling.rootSystem a
  let i := C.proj.comp (K̃[C, θ]).subtype
  let d := LieGroups.homLieHom i hi
  let : Finite i.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hdi : Function.Injective d := injective_mfderiv_of_finite_ker i hi
  let z := compactRootVectors hR
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  have hZ (j : a.root) : d (z j) = Z j :=
    (hR.2.2.2.2.2 j).2.1.mfderiv_rootCompactGenerator hi
  let ϑ := mulAutDifferential θ hθ hθi
  let D := (LieGroups.lieAdjoint (I := IG) (i m)).toLinearMap
  have hnat (X : GroupLieAlgebra IK K̃[C, θ]) :
      d (LieGroups.lieAdjoint (I := IK) m X) = D (d X) :=
    LieGroups.homLieDifferential_adjoint i hi m X
  have hRange : d.toLinearMap.range = (fixedLieSubalgebra ϑ).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  let : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  have hφ (j : a.root) := (hR.2.2.2.2.2 j).1
  have hφne (j : a.root) := (hφ j).2.1
  have hφE (j : a.root) := (hφ j).2.2.2.1
  have hφθ (j : a.root) := (hφ j).2.2.2.2.2
  have hAll : Submodule.span ℝ (Set.range Z) = (fixedLieSubalgebra ϑ).toSubmodule :=
    span_normalizedRootGenerators_eq_fixed a ϑ ha φ hφne hφE hφθ
  obtain ⟨S, hSU, hs, hcentral⟩ := exists_stronglyOrthogonal_centralizer_in_compactRootSpanInAddSubgroup
    a (P.posRootForm ℤ) U ϑ ha φ hφne hφE hφθ
  have hzfix (j : a.root) (hj : j ∈ S) :
      LieGroups.lieAdjoint (I := IK) m (z j) = z j := by
    apply hdi
    rw [hnat, hZ]
    exact (hU j).trans (if_pos (hSU j hj))
  refine ⟨S, hs, hzfix, fun X hx ↦ ?_⟩
  have hX : d X ∈ compactRootSpanInAddSubgroup a φ U := by
    rw [← compactRootSpanInAddSubgroup_eq_inf_fixed a φ U D hU, hAll]
    constructor
    · rw [← hRange]
      exact ⟨X, rfl⟩
    · exact sub_eq_zero.mpr ((hnat X).symm.trans (congrArg d hx))
  have hmap : (Submodule.span ℝ (z '' (↑S : Set a.root))).map d.toLinearMap =
      Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [Submodule.map_span, Set.image_image]
    exact congrArg (fun F : a.root → GroupLieAlgebra IG G ↦
      Submodule.span ℝ (F '' (↑S : Set a.root))) (funext hZ)
  constructor
  · intro h
    have ht := hcentral (d X) hX (fun j hj ↦ by
      have hh : d ⁅z j, X⁆ = d 0 := congrArg d (h j hj)
      rw [d.map_lie, hZ, map_zero] at hh
      exact hh)
    rw [← hmap] at ht
    obtain ⟨Y, hy, heq⟩ := ht
    exact hdi heq ▸ hy
  · intro hx
    have hcomm (j k : a.root) (hj : j ∈ S) (hk : k ∈ S) : ⁅z j, z k⁆ = 0 := by
      by_cases heq : j = k
      · subst k
        exact lie_self _
      · apply hdi
        rw [d.map_lie, hZ, hZ, map_zero]
        exact (normalizedRootGenerator_lie_eq_zero_of_stronglyOrthogonal a ϑ ha j k
          (hs hj hk heq) (φ j) (φ k) (hφne k) (hφE j) (hφE k) (hφθ j) (hφθ k)).1
    intro j hj
    have hle : Submodule.span ℝ (z '' (↑S : Set a.root)) ≤
        (LieAlgebra.ad ℝ (GroupLieAlgebra IK K̃[C, θ]) (z j)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, rfl⟩
      exact hcomm j k hj hk
    exact hle hx

end Langlands.RealCoveringGroups
