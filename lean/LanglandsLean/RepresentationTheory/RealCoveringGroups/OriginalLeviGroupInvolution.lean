import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-! # The original involution on the imaginary-parameter Levi subgroup -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- The original involution restricts to the actual centralizer of the imaginary
parameter and its differential commutes with the subgroup differential.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_mulAut_imaginaryParameterGroupCentralizer
    {EG EJ G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G] [BoundarylessManifold (Chart EG) G]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [CompleteSpace EJ] [FiniteDimensional ℝ EJ]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G)) [a.IsCartanSubalgebra]
    (ν : a →ₗ[ℝ] ℂ)
    (J : Subgroup G) (hJ : J = imaginaryParameterGroupCentralizer a ν)
    [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    (hj : ContMDiff (Chart EJ) (Chart EG) ∞ J.subtype)
    (θ : MulAut G) (hs : ContMDiff (Chart EG) (Chart EG) ∞ θ)
    (hi : ContMDiff (Chart EG) (Chart EG) ∞ θ.symm)
    (hinv : Function.Involutive θ)
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : GroupLieAlgebra (Chart EG) G) = -x) :
    ∃ θJ : MulAut J, (∀ x : J, (θJ x : G) = θ (x : G)) ∧ Function.Involutive θJ ∧
      ∃ (hsJ : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ)
        (hiJ : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ.symm),
        ∀ X : GroupLieAlgebra (Chart EJ) J,
          mfderiv (Chart EJ) (Chart EG) J.subtype (1 : J) (mulAutDifferential θJ hsJ hiJ X) =
            mulAutDifferential θ hs hi
              (mfderiv (Chart EJ) (Chart EG) J.subtype (1 : J) X) := by
  let H := imaginaryParameterElement a ν
  let γ (t : ℝ) := lieGroupExp (I := Chart EG) (t • (H : GroupLieAlgebra (Chart EG) G))
  have hrev (t : ℝ) : θ (γ t) = γ (-t) := by
    change θ.toMonoidHom (lieGroupExp (I := Chart EG)
      (t • (H : GroupLieAlgebra (Chart EG) G))) = _
    rw [lieGroupExp_naturality θ.toMonoidHom hs]
    change lieGroupExp (I := Chart EG)
      (mulAutDifferential θ hs hi (t • (H : GroupLieAlgebra (Chart EG) G))) = γ (-t)
    rw [map_smul, ha H]
    simp only [γ, smul_neg, neg_smul]
  have hmem (x : J) : θ (x : G) ∈ J := by
    have hx : (x : G) ∈ Subgroup.centralizer (Set.range γ) := by
      simpa only [hJ, imaginaryParameterGroupCentralizer] using x.property
    have hm : θ (x : G) ∈ imaginaryParameterGroupCentralizer a ν → θ (x : G) ∈ J :=
      fun hx ↦ hJ.symm ▸ hx
    apply hm
    change θ (x : G) ∈ Subgroup.centralizer (Set.range γ)
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    rintro _ ⟨t, rfl⟩
    have h := congrArg θ (hx (γ (-t)) ⟨-t, rfl⟩)
    simpa only [map_mul, hrev, neg_neg] using h
  let θJ : MulAut J :=
    { toFun := fun x ↦ ⟨θ (x : G), hmem x⟩
      invFun := fun x ↦ ⟨θ (x : G), hmem x⟩
      left_inv := fun x ↦ Subtype.ext (hinv x)
      right_inv := fun x ↦ Subtype.ext (hinv x)
      map_mul' := fun x y ↦ Subtype.ext (θ.map_mul (x : G) (y : G)) }
  have hsJ : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom θJ.toMonoidHom
      ((hs.continuous.comp continuous_subtype_val).subtype_mk _)
  have hiJ : ContMDiff (Chart EJ) (Chart EJ) ∞ θJ.symm := hsJ
  refine ⟨θJ, fun _ ↦ rfl, fun x ↦ Subtype.ext (hinv x), hsJ, hiJ, ?_⟩
  intro X
  have hleft := LieGroups.homLieDifferential_comp θJ.toMonoidHom J.subtype hsJ hj
  have hright := LieGroups.homLieDifferential_comp J.subtype θ.toMonoidHom hj hs
  have heq : J.subtype.comp θJ.toMonoidHom = θ.toMonoidHom.comp J.subtype := by
    ext x
    rfl
  rw [heq, hright] at hleft
  exact (DFunLike.congr_fun hleft X).symm

set_option backward.isDefEq.respectTransparency false in
/-- The original Cartan subgroup lies in the imaginary-parameter Levi.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem le_imaginaryParameterGroupCentralizer_of_cartan
    {EG EA G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G] [BoundarylessManifold (Chart EG) G]
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
    [IsKilling ℝ (GroupLieAlgebra (Chart EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G)) [a.IsCartanSubalgebra]
    (ν : a →ₗ[ℝ] ℂ) (A : Subgroup G) [ChartedSpace EA A] [LieGroup (Chart EA) ∞ A]
    [BoundarylessManifold (Chart EA) A]
    (hA : IsSubgroupLieAlgebra (I := Chart EG) (IS := Chart EA) A a)
    (hcomm : ∀ x y : A, Commute (x : G) (y : G)) :
    A ≤ imaginaryParameterGroupCentralizer a ν := by
  let H := imaginaryParameterElement a ν
  let Y := (subgroupLieAlgebraEquiv A hA).symm H
  have hY : mfderiv (Chart EA) (Chart EG) A.subtype (1 : A) Y =
      (H : GroupLieAlgebra (Chart EG) G) :=
    (subgroupLieAlgebraEquiv_apply A hA Y).symm.trans
      (congrArg Subtype.val ((subgroupLieAlgebraEquiv A hA).apply_symm_apply H))
  intro x hx
  change x ∈ Subgroup.centralizer (Set.range (fun t : ℝ ↦
    lieGroupExp (I := Chart EG) (t • (H : GroupLieAlgebra (Chart EG) G))))
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨t, rfl⟩
  have he := lieGroupExp_naturality (I := Chart EA) (J := Chart EG) A.subtype hA.1 (t • Y)
  rw [map_smul, hY] at he
  change lieGroupExp (I := Chart EG) (t • (H : GroupLieAlgebra (Chart EG) G)) * x =
    x * lieGroupExp (I := Chart EG) (t • (H : GroupLieAlgebra (Chart EG) G))
  rw [← he]
  exact (hcomm (lieGroupExp (I := Chart EA) (t • Y)) ⟨x, hx⟩).eq

/-- The Levi fixed subgroup, Cartan, and compact Cartan intersection are
the inverse images of the original ambient subgroups.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem levi_cartanSubgroups_eq_comap {G : Type*} [Group G]
    (B J : Subgroup G) (θ : MulAut G) (θJ : MulAut J)
    (hθ : Function.Involutive θ) (hθJ : Function.Involutive θJ)
    (h : ∀ x : J, (θJ x : G) = θ (x : G)) :
    let BJ := B.comap J.subtype
    cartanFixedSubgroup θJ = (cartanFixedSubgroup θ).comap J.subtype ∧
      borelThetaIntersection θJ BJ = (borelThetaIntersection θ B).comap J.subtype ∧
      compactCartanIntersection θJ BJ = (compactCartanIntersection θ B).comap J.subtype := by
  intro BJ
  have hK : cartanFixedSubgroup θJ = (cartanFixedSubgroup θ).comap J.subtype := by
    ext x
    change θJ x = x ↔ θ (x : G) = (x : G)
    rw [← h x]
    exact ⟨congrArg Subtype.val, Subtype.ext⟩
  refine ⟨hK, ?_, ?_⟩
  · ext x
    change x ∈ borelThetaIntersection θJ BJ ↔ (x : G) ∈ borelThetaIntersection θ B
    rw [mem_borelThetaIntersection_iff θJ BJ hθJ, mem_borelThetaIntersection_iff θ B hθ]
    change ((x : G) ∈ B ∧ (θJ x : G) ∈ B) ↔ _
    rw [h x]
  · rw [compactCartanIntersection_eq, compactCartanIntersection_eq, hK]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual Cartan inclusion in the Levi has the inverse image of the
ambient Cartan Lie algebra as its differential range.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem isSubgroupLieAlgebra_cartan_subgroupOf_levi
    {EA EC EJ EG G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [CompleteSpace EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [CompleteSpace EJ] [FiniteDimensional ℝ EJ]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [ChartedSpace EG G] [LieGroup (Chart EG) ∞ G]
    (A J : Subgroup G) (hAJ : A ≤ J)
    [ChartedSpace EA A] [LieGroup (Chart EA) ∞ A]
    [ChartedSpace EJ J] [LieGroup (Chart EJ) ∞ J]
    [ChartedSpace EC (A.subgroupOf J)] [LieGroup (Chart EC) ∞ (A.subgroupOf J)]
    (hJ : ContMDiff (Chart EJ) (Chart EG) ∞ J.subtype)
    (d : GroupLieAlgebra (Chart EJ) J →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart EG) G)
    (hd : ∀ X, d X = mfderiv (Chart EJ) (Chart EG) J.subtype (1 : J) X)
    (hdi : Function.Injective d)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart EG) G))
    (hA : IsSubgroupLieAlgebra (I := Chart EG) (IS := Chart EA) A a) :
    IsSubgroupLieAlgebra (I := Chart EJ) (IS := Chart EC) (A.subgroupOf J) (a.comap d) := by
  let S := A.subgroupOf J
  let e := Subgroup.subgroupOfEquivOfLe hAJ
  have hS : ContMDiff (Chart EC) (Chart EJ) ∞ S.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom S.subtype continuous_subtype_val
  have he : ContMDiff (Chart EC) (Chart EA) ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.toMonoidHom
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hei : ContMDiff (Chart EA) (Chart EC) ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm.toMonoidHom
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  let D := LieGroups.homLieDifferential (I := Chart EC) (J := Chart EJ) S.subtype
  let DA := LieGroups.homLieDifferential (I := Chart EA) (J := Chart EG) A.subtype
  let E := LieGroups.equivLieEquiv e he hei
  have heq : J.subtype.comp S.subtype = A.subtype.comp e.toMonoidHom := by
    ext x
    rfl
  have hcomm (X : GroupLieAlgebra (Chart EC) S) : d (D X) = DA (E X) := by
    have h₁ := LieGroups.homLieDifferential_comp S.subtype J.subtype hS hJ
    have h₂ := LieGroups.homLieDifferential_comp e.toMonoidHom A.subtype he hA.1
    rw [heq, h₂] at h₁
    exact (hd _).trans (DFunLike.congr_fun h₁ X).symm
  refine ⟨hS, ?_, ?_⟩
  · intro X Y hXY
    apply E.injective
    apply hA.2.1
    change DA (E X) = DA (E Y)
    rw [← hcomm, ← hcomm]
    exact congrArg d hXY
  · change D.toLinearMap.range = (a.comap d).toSubmodule
    ext X
    change (∃ Y, D Y = X) ↔ d X ∈ a
    constructor
    · rintro ⟨Y, rfl⟩
      rw [hcomm]
      change DA (E Y) ∈ a.toSubmodule
      have hr : DA (E Y) ∈ DA.toLinearMap.range := ⟨E Y, rfl⟩
      rw [← show DA.toLinearMap.range = a.toSubmodule from hA.2.2]
      exact hr
    · intro hX
      have hr : d X ∈ DA.toLinearMap.range := by
        rw [show DA.toLinearMap.range = a.toSubmodule from hA.2.2]
        exact hX
      obtain ⟨Y, hY⟩ := hr
      refine ⟨E.symm Y, hdi ?_⟩
      rw [hcomm, E.apply_symm_apply]
      exact hY

end Langlands.RealCoveringGroups
