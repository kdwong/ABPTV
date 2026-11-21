import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPositiveDeterminant
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # The Cayley atlas on the orthogonal determinant kernel -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "d" => GeneralLinearGroup.det.comp (K).subtype
local notation "V" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))

/-- The standard special orthogonal inclusion is an isomorphism onto
the determinant kernel.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeASpecialOrthogonalEquivDeterminantKernel : SO ≃* H :=
  MulEquiv.ofBijective typeASpecialOrthogonalToDeterminantKernel
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun a : H ↦ (a.val.val : M)) h),
      typeASpecialOrthogonalToDeterminantKernel_surjective⟩

set_option backward.isDefEq.respectTransparency false in
/-- The standard identification with the determinant kernel preserves
the topology of the actual matrix groups.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeASpecialOrthogonalHomeomorphDeterminantKernel : SO ≃ₜ H := by
  let e := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  let a (s : SO) := typeAOrthogonalToGeneralLinear J
    ⟨s.val, (Matrix.mem_specialOrthogonalGroup_iff.mp s.property).1⟩
  have ha : Continuous a := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩
  have he (s : SO) : (e s).val.val = a s := Units.ext rfl
  refine ⟨e.toEquiv, ?_, ?_⟩
  · change Continuous e
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun s : SO ↦ (e s).val.val)
    simp_rw [he]
    exact ha
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    change Continuous (fun k : H ↦ (e.symm k).val)
    have hg (k : H) : (e.symm k).val = (k.val.val : M) :=
      congrArg (fun x : H ↦ (x.val.val : M)) (e.apply_symm_apply k)
    simp_rw [hg]
    exact Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- The determinant kernel carries the pullback of the standard
special orthogonal Cayley atlas.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
@[instance_reducible]
def typeADeterminantKernelChartedSpace : ChartedSpace V H :=
  localHomeomorphPullbackChartedSpace
    (typeASpecialOrthogonalHomeomorphDeterminantKernel (J := J)).symm.isLocalHomeomorph

/-- The inverse standard identification is smooth in the pulled-back atlas.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem contMDiff_typeADeterminantKernel_to_specialOrthogonal :
    let := typeADeterminantKernelChartedSpace (J := J)
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
      (typeASpecialOrthogonalEquivDeterminantKernel (J := J)).symm := by
  let := typeADeterminantKernelChartedSpace (J := J)
  change ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
    (typeASpecialOrthogonalEquivDeterminantKernel (J := J)).symm
  exact (localHomeomorphPullback_isLocalDiffeomorph
    (typeASpecialOrthogonalHomeomorphDeterminantKernel (J := J)).symm.isLocalHomeomorph).contMDiff

/-- The determinant kernel is compact in the inherited topology.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem compactSpace_typeADeterminantKernel : CompactSpace (H : Type _) := by
  let e := typeASpecialOrthogonalHomeomorphDeterminantKernel (J := J)
  refine ⟨?_⟩
  rw [← e.surjective.range_eq]
  exact isCompact_range e.continuous

/-- The determinant kernel in the orthogonal group is open. The group is
given its topology as a subgroup of the general linear group.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem isOpen_typeAOrthogonalDeterminantKernel : IsOpen ((H) : Set K) := by
  let : (H).FiniteIndex := finiteIndex_typeAOrthogonalDeterminantKernel
  apply (H).isOpen_of_isClosed_of_finiteIndex
  have hc : Continuous (fun k : K ↦ ((k.val : GL) : M).det) :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
  convert isClosed_eq hc (continuous_const (y := (1 : ℝ))) using 1
  ext k
  change (d) k = 1 ↔ ((k.val : GL) : M).det = 1
  refine ⟨congrArg Units.val, fun hk ↦ ?_⟩
  apply Units.ext
  exact hk

/-- The coordinate reflection as an element of the orthogonal subgroup.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
def typeAOrthogonalReflection (j : J) : K :=
  ⟨typeAOrthogonalDeterminantRepresentative j,
    (mem_typeAGeneralLinearOrthogonalSubgroup _).mpr
      (typeAOrthogonalDeterminantRepresentative_orthogonal j)⟩

private theorem typeAOrthogonalReflection_det (j : J) :
    (d) (typeAOrthogonalReflection j) = -1 :=
  Units.ext (typeAOrthogonalDeterminantRepresentative_det j)

/-- Every orthogonal element lies either in the determinant kernel or
in its left translate by the coordinate reflection.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem typeAOrthogonal_mem_kernel_or_translate (j : J) (k : K) :
    k ∈ H ∨ (typeAOrthogonalReflection j)⁻¹ * k ∈ H := by
  have hk := (mem_typeAGeneralLinearOrthogonalSubgroup k.val).mp k.property
  have he := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff J ℝ).mp hk)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  rcases mul_self_eq_one_iff.mp he with hp | hn
  · exact Or.inl (Units.ext hp)
  · have hn' : (d) k = -1 := Units.ext hn
    right
    change (d) ((typeAOrthogonalReflection j)⁻¹ * k) = 1
    rw [map_mul, map_inv, typeAOrthogonalReflection_det, hn', inv_mul_cancel]

/-- The orthogonal subgroup of the real general linear group is compact.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem compactSpace_typeAGeneralLinearOrthogonalSubgroup (j : J) : CompactSpace (K : Type _) := by
  let : CompactSpace (H : Type _) := compactSpace_typeADeterminantKernel
  let r := typeAOrthogonalReflection j
  have hcover : (Set.univ : Set K) =
      Set.range (fun h : H ↦ h.val) ∪ Set.range (fun h : H ↦ r * h.val) := by
    ext k
    simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_range]
    rcases typeAOrthogonal_mem_kernel_or_translate j k with h | h
    · exact Or.inl ⟨⟨k, h⟩, rfl⟩
    · exact Or.inr ⟨⟨r⁻¹ * k, h⟩, by simp⟩
  refine ⟨?_⟩
  rw [hcover]
  exact (isCompact_range continuous_subtype_val).union
    (isCompact_range (continuous_const.mul continuous_subtype_val))

private def typeAOrthogonalCosetRepresentative (j : J) (k : K) : K := by
  classical
  exact if k ∈ H then 1 else typeAOrthogonalReflection j

private theorem typeAOrthogonal_chosen_translate_mem_kernel (j : J) (k : K) :
    (typeAOrthogonalCosetRepresentative j k)⁻¹ * k ∈ H := by
  classical
  by_cases hk : k ∈ H
  · simpa only [typeAOrthogonalCosetRepresentative, if_pos hk, inv_one, one_mul] using hk
  · simpa only [typeAOrthogonalCosetRepresentative, if_neg hk] using
      (typeAOrthogonal_mem_kernel_or_translate j k).resolve_left hk

private theorem typeAOrthogonal_cosetRepresentative_eq (j : J) {k x : K}
    (hx : (typeAOrthogonalCosetRepresentative j k)⁻¹ * x ∈ H) :
    typeAOrthogonalCosetRepresentative j x = typeAOrthogonalCosetRepresentative j k := by
  classical
  by_cases hk : k ∈ H
  · have hx' : x ∈ H := by
      simpa only [typeAOrthogonalCosetRepresentative, if_pos hk, inv_one, one_mul] using hx
    simp only [typeAOrthogonalCosetRepresentative, if_pos hk, if_pos hx']
  · have hx' : x ∉ H := by
      intro h
      have hr := (H).mul_mem hx ((H).inv_mem h)
      simp only [typeAOrthogonalCosetRepresentative, if_neg hk, mul_assoc, mul_inv_cancel,
        mul_one] at hr
      have hd : (d) ((typeAOrthogonalReflection j)⁻¹) = 1 := hr
      rw [map_inv, typeAOrthogonalReflection_det] at hd
      have hh : (-1 : ℝ) = 1 := by simpa using congrArg Units.val hd
      norm_num at hh
    simp only [typeAOrthogonalCosetRepresentative, if_neg hk, if_neg hx']

private def typeAOrthogonalNormalize (j : J) (k : K) : H :=
  ⟨(typeAOrthogonalCosetRepresentative j k)⁻¹ * k,
    typeAOrthogonal_chosen_translate_mem_kernel j k⟩

private theorem isLocalHomeomorph_typeAOrthogonalNormalize (j : J) :
    IsLocalHomeomorph (typeAOrthogonalNormalize j) := by
  let h := (isOpen_typeAOrthogonalDeterminantKernel (J := J)).isOpenEmbedding_subtypeVal
  let e : OpenPartialHomeomorph H K := h.toOpenPartialHomeomorph Subtype.val
  have ht : e.target = (H : Set K) := by
    rw [show e.target = Set.range (Subtype.val : H → K) from
      h.toOpenPartialHomeomorph_target Subtype.val, Subtype.range_coe]
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  apply IsLocalHomeomorphOn.mk
  intro k _
  let r := typeAOrthogonalCosetRepresentative j k
  let f := (Homeomorph.mulLeft r⁻¹).transOpenPartialHomeomorph e.symm
  have hf (x : K) : x ∈ f.source ↔ r⁻¹ * x ∈ H := by
    change r⁻¹ * x ∈ e.target ↔ _
    rw [ht]
    rfl
  refine ⟨f, (hf k).mpr (typeAOrthogonal_chosen_translate_mem_kernel j k), ?_⟩
  intro x hx
  have hx' := (hf x).mp hx
  apply Subtype.ext
  change (typeAOrthogonalCosetRepresentative j x)⁻¹ * x = (e.symm (r⁻¹ * x)).val
  rw [typeAOrthogonal_cosetRepresentative_eq j hx']
  exact (h.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨_, hx'⟩, rfl⟩).symm

/-- The orthogonal subgroup has the Cayley atlas obtained by translating
its two open determinant cosets to the determinant kernel.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
@[instance_reducible]
def typeAOrthogonalChartedSpace (j : J) : ChartedSpace V K :=
  let := typeADeterminantKernelChartedSpace (J := J)
  localHomeomorphPullbackChartedSpace (isLocalHomeomorph_typeAOrthogonalNormalize j)

set_option backward.isDefEq.respectTransparency false in
/-- The determinant-coset translation of an orthogonal element to the
special orthogonal group is smooth for the orthogonal Cayley atlas.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem exists_typeAOrthogonalSmooth_specialOrthogonalFactor (j : J) :
    let := typeAOrthogonalChartedSpace j
    let ι := (H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))
    ∃ s : K → SO, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ s ∧
      ∀ k, ι (s k) = k ∨ typeAOrthogonalReflection j * ι (s k) = k := by
  classical
  intro atlas ι
  let := atlas
  let := typeADeterminantKernelChartedSpace (J := J)
  let e := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  let s : K → SO := fun k ↦ e.symm (typeAOrthogonalNormalize j k)
  refine ⟨s, contMDiff_typeADeterminantKernel_to_specialOrthogonal.comp
    (localHomeomorphPullback_isLocalDiffeomorph
      (isLocalHomeomorph_typeAOrthogonalNormalize j)).contMDiff, ?_⟩
  intro k
  have hs : ι (s k) = ((typeAOrthogonalNormalize j k : H) : K) :=
    congrArg Subtype.val (e.apply_symm_apply (typeAOrthogonalNormalize j k))
  rw [hs]
  by_cases hk : k ∈ H
  · left
    simp only [typeAOrthogonalNormalize, typeAOrthogonalCosetRepresentative, if_pos hk,
      inv_one, one_mul]
  · right
    simp only [typeAOrthogonalNormalize, typeAOrthogonalCosetRepresentative, if_neg hk,
      mul_inv_cancel_left]

private theorem contMDiff_typeADeterminantKernel_to_generalLinear :
    let := typeADeterminantKernelChartedSpace (J := J)
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ (fun h : H ↦ (h.val : GL)) := by
  let := typeADeterminantKernelChartedSpace (J := J)
  have hs := contMDiff_typeADeterminantKernel_to_specialOrthogonal (J := J)
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hm (h : H) :
      ((typeASpecialOrthogonalEquivDeterminantKernel (J := J)).symm h).val =
        (h.val.val : M) :=
    congrArg (fun x : H ↦ (x.val.val : M))
      ((typeASpecialOrthogonalEquivDeterminantKernel (J := J)).apply_symm_apply h)
  simpa only [Function.comp_def, hm] using contMDiff_specialOrthogonalCayley_coe.comp hs

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the orthogonal subgroup into the general linear group
is smooth for the Cayley atlas on its open determinant cosets.

Blueprint: unitary_shimura.type_a_positive_determinant
-/
theorem contMDiff_typeAOrthogonal_subtype (j : J) :
    let := typeAOrthogonalChartedSpace j
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ ((K).subtype : K → GL) := by
  let := typeADeterminantKernelChartedSpace (J := J)
  let := typeAOrthogonalChartedSpace j
  change ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞ ((K).subtype : K → GL)
  have hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, M) ∞
      (fun k : K ↦ ((typeAOrthogonalNormalize j k).val : GL)) :=
    contMDiff_typeADeterminantKernel_to_generalLinear.comp
      (localHomeomorphPullback_isLocalDiffeomorph
        (isLocalHomeomorph_typeAOrthogonalNormalize j)).contMDiff
  intro k
  let r := typeAOrthogonalCosetRepresentative j k
  have hopen : IsOpen ((fun x : K ↦ r⁻¹ * x) ⁻¹' (H : Set K)) :=
    (isOpen_typeAOrthogonalDeterminantKernel (J := J)).preimage (continuous_const.mul continuous_id)
  have hk : k ∈ (fun x : K ↦ r⁻¹ * x) ⁻¹' (H : Set K) :=
    typeAOrthogonal_chosen_translate_mem_kernel j k
  apply (contMDiffAt_const (c := (r : GL)).mul hf.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hk] with x hx
  change (x : GL) = (r : GL) * ((typeAOrthogonalNormalize j x).val : GL)
  have he : typeAOrthogonalCosetRepresentative j x = r :=
    typeAOrthogonal_cosetRepresentative_eq j hx
  simp only [typeAOrthogonalNormalize, he, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The orthogonal Cayley atlas tests smoothness on the matrix map.

Blueprint: unitary_shimura.type_a_orthogonal_cayley_lie_group
-/
theorem contMDiff_into_typeAOrthogonalCayley_iff {E P X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace P] {I : ModelWithCorners ℝ E P}
    [TopologicalSpace X] [ChartedSpace P X] (j : J) (f : X → K) :
    let := typeAOrthogonalChartedSpace j
    ContMDiff I 𝓘(ℝ, V) ∞ f ↔ ContMDiff I 𝓘(ℝ, M) ∞ (fun x ↦ (f x).val.val) := by
  let := typeADeterminantKernelChartedSpace (J := J)
  let := typeAOrthogonalChartedSpace j
  constructor
  · intro h
    exact Units.contMDiff_val.comp ((contMDiff_typeAOrthogonal_subtype j).comp h)
  · intro h x
    have hc : Continuous f := by
      apply continuous_induced_rng.mpr
      have he : IsOpenEmbedding (Units.val : GL → M) := Units.isOpenEmbedding_val
      exact he.isEmbedding.continuous_iff.mpr h.continuous
    let e := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
    let g := typeAOrthogonalNormalize j ∘ f
    have hg : Continuous g := (isLocalHomeomorph_typeAOrthogonalNormalize j).continuous.comp hc
    apply (contMDiffAt_into_pullback (isLocalHomeomorph_typeAOrthogonalNormalize j)).mpr
    refine ⟨hc.continuousAt, ?_⟩
    apply (contMDiffAt_into_pullback
      (typeASpecialOrthogonalHomeomorphDeterminantKernel (J := J)).symm.isLocalHomeomorph).mpr
    refine ⟨hg.continuousAt, ?_⟩
    change ContMDiffAt I 𝓘(ℝ, V) ∞ (e.symm ∘ g) x
    apply contMDiffAt_into_specialOrthogonalCayley
    let r := typeAOrthogonalCosetRepresentative j (f x)
    have hopen : IsOpen ((fun y : X ↦ r⁻¹ * f y) ⁻¹' (H : Set K)) :=
      (isOpen_typeAOrthogonalDeterminantKernel (J := J)).preimage (continuous_const.mul hc)
    have hx : r⁻¹ * f x ∈ H := typeAOrthogonal_chosen_translate_mem_kernel j (f x)
    let L : M →L[ℝ] M := (LinearMap.mulLeft ℝ ((r : GL)⁻¹ : GL).val).toContinuousLinearMap
    apply (L.contDiff.contMDiff.contMDiffAt.comp x h.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hr : typeAOrthogonalCosetRepresentative j (f y) = r :=
      typeAOrthogonal_cosetRepresentative_eq j hy
    have he := congrArg (fun t : H ↦ (t.val.val : M)) (e.apply_symm_apply (g y))
    change (e.symm (g y)).val = (g y).val.val at he
    change (e.symm (g y)).val = ((r : GL)⁻¹ : GL).val * (f y).val.val
    rw [he]
    change ((typeAOrthogonalNormalize j (f y)).val.val : M) = _
    simp only [typeAOrthogonalNormalize, hr, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The orthogonal Cayley atlas makes the actual matrix group a Lie group.

Blueprint: unitary_shimura.type_a_orthogonal_cayley_lie_group
-/
theorem lieGroup_typeAOrthogonal (j : J) :
    let := typeAOrthogonalChartedSpace j
    LieGroup 𝓘(ℝ, V) ∞ K := by
  let := typeADeterminantKernelChartedSpace (J := J)
  let : IsManifold 𝓘(ℝ, V) ∞ (H : Type _) := localHomeomorphPullback_isManifold
    (typeASpecialOrthogonalHomeomorphDeterminantKernel (J := J)).symm.isLocalHomeomorph
  let := typeAOrthogonalChartedSpace j
  let : IsManifold 𝓘(ℝ, V) ∞ (K : Type _) :=
    localHomeomorphPullback_isManifold (isLocalHomeomorph_typeAOrthogonalNormalize j)
  have h := contMDiff_typeAOrthogonal_subtype j
  exact {
    contMDiff_mul := (contMDiff_into_typeAOrthogonalCayley_iff j _).mpr
      (Units.contMDiff_val.comp ((h.comp contMDiff_fst).mul (h.comp contMDiff_snd)))
    contMDiff_inv := (contMDiff_into_typeAOrthogonalCayley_iff j _).mpr
      (Units.contMDiff_val.comp h.inv) }

/-- The special orthogonal inclusion is smooth for these two Cayley atlases.

Blueprint: unitary_shimura.type_a_orthogonal_cayley_lie_group
-/
theorem contMDiff_typeASpecialOrthogonal_inclusion (j : J) :
    let := typeAOrthogonalChartedSpace j
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
      ((H).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J))) :=
  (contMDiff_into_typeAOrthogonalCayley_iff j _).mpr (contMDiff_specialOrthogonalCayley_coe (J := J))

end Langlands.RealCoveringGroups
