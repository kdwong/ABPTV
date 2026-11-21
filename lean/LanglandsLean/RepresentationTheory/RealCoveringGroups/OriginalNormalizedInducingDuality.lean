import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanRootTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuineNormalizedInducingDifferential
import Mathlib.Tactic.Ring

/-! # Pairing the original normalized inducing differentials -/

noncomputable section

open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

private theorem normalizedCartanWeight_conj_add_negConj
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) (X : A) :
    let ν' := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    conj ((ν + ρ) X) + (ν' + ρ) X = ((∑ α ∈ roots, α) X : ℂ) := by
  intro ν' ρ
  let a := (∑ α ∈ roots, α) X
  have hρ : ρ X = (((1 / 2 : ℝ) * a : ℝ) : ℂ) := by
    change (1 / 2 : ℝ) • (a : ℂ) = _
    rw [Complex.real_smul, Complex.ofReal_mul]
  change conj (ν X + ρ X) + (-conj (ν X) + ρ X) = (a : ℂ)
  rw [hρ, map_add, Complex.conj_ofReal, Complex.ofReal_mul]
  norm_num
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the original normalized inducing differentials at
negative conjugate parameters leaves precisely the sum of the roots
evaluated on the Cartan logarithm differential.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem normalizedInducingRepresentation_mfderiv_one_pair_negConj
    {EB HB B A M W : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] [Group B] [TopologicalSpace B] [ChartedSpace HB B]
    (IB : ModelWithCorners ℝ EB HB)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W]
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hm : Continuous m)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (v w : W) (Y : TangentSpace IB (1 : B)) :
    let ν' := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
    let X := mfderiv IB 𝓘(ℝ, A) (fun x : B ↦ (logA x).toAdd) 1 Y
    let D (η : A →ₗ[ℝ] ℂ) (u : W) :=
      mfderiv IB 𝓘(ℝ, W) (fun p : B ↦ normalizedInducingRepresentation m logA δ roots η p u) 1 Y
    b (D ν v) w + b v (D ν' w) = ((∑ α ∈ roots, α) X : ℂ) * b v w := by
  intro ν' X D
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  have hD (η : A →ₗ[ℝ] ℂ) (u : W) : D η u = (η + ρ) X • u :=
    normalizedInducingRepresentation_mfderiv_one IB m logA δ roots η hm hlog u Y
  rw [hD ν v, hD ν' w, map_smulₛₗ, LinearMap.smul_apply, map_smul]
  change conj ((ν + ρ) X) * b v w + (ν' + ρ) X * b v w = _
  rw [← add_mul, normalizedCartanWeight_conj_add_negConj roots ν X]


section BorelTrace

open LieAlgebra LieModule
open scoped Classical

local instance originalBorelTraceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EB HB B EG HG G A R : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [CompleteSpace EB]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HB] [TopologicalSpace HG]
  (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
  [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
  [BoundarylessManifold IB B] [T2Space B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local instance originalBorelTraceTangentFiniteDimensional {E H Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group Q] [TopologicalSpace Q] [ChartedSpace H Q] :
    FiniteDimensional ℝ (GroupLieAlgebra I Q) :=
  inferInstanceAs (FiniteDimensional ℝ E)

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  (j : B →* G) (hj : ContMDiff IB IG ∞ j)
  (hji : Function.Injective (LieGroups.homLieDifferential (I := IB) (J := IG) j))
  (r : G →* Rˣ) (hr : ContMDiff IG 𝓘(ℝ, R) ∞ r)
  (hri : Function.Injective (LieGroups.homLieDifferential (I := IG) (J := 𝓘(ℝ, R)) r))
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (positive : Finset a.root) (c : a ≃ₗ[ℝ] A)
  (logA : B →* Multiplicative A)
  (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b : B ↦ (logA b).toAdd))

variable
  (hImage : (LieGroups.homLieHom j hj).toLinearMap.range = a.toSubmodule ⊔
    ⨆ α : {α : a.root // α ∈ positive}, (rootSpace a α.1.1).toSubmodule)
  (hCartan : ∀ (Y : GroupLieAlgebra IB B) (hY : LieGroups.homLieHom j hj Y ∈ a),
    mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
      c ⟨(LieGroups.homLieHom j hj) Y, hY⟩)

include hji hr hri hlog hImage hCartan

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ A] in
/-- The logarithmic sum of the original positive roots is the adjoint trace
on the original Borel Lie algebra. The homomorphism to the linear group may
be the Borel inclusion or the corresponding inclusion followed by the
covering projection.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem originalBorel_logarithmic_root_sum_eq_trace_ad (Y : GroupLieAlgebra IB B) :
    (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α)
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) =
      LinearMap.trace ℝ (GroupLieAlgebra IB B) (LieAlgebra.ad ℝ (GroupLieAlgebra IB B) Y) := by
  classical
  let P : Set a.root := ↑positive
  let αA (α : a.root) := (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap
  let S : GroupLieAlgebra IB B →ₗ[ℝ] ℝ :=
    (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α).comp ((mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) (1 : B))).toLinearMap
  have hαA : Function.Injective αA := by
    intro α β h
    apply Subtype.ext
    ext X
    have he := LinearMap.congr_fun h (c X)
    simpa only [αA, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Weight.toLinear_apply] using he
  have hsum (X : a) : (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α) (c X) =
      ∑ α : P, α.1.1 X := by
    rw [LinearMap.sum_apply]
    change ∑ α ∈ positive.image αA,
      α (c X) = _
    rw [Finset.sum_image (fun α _ β _ h ↦ hαA h)]
    simp only [αA, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Weight.toLinear_apply]
    have he := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset a.root))
      (p := fun α ↦ α ∈ positive) (fun α ↦ α.1 X)
    have hs : (Finset.univ : Finset a.root).filter (fun α ↦ α ∈ positive) = positive := by
      ext α
      simp
    rw [Finset.subtype_univ, hs] at he
    exact he.symm
  let rb := r.comp j
  have hrb : ContMDiff IB 𝓘(ℝ, R) ∞ rb := hr.comp hj
  have hrbi : Function.Injective (LieGroups.homLieDifferential (I := IB) (J := 𝓘(ℝ, R)) rb) := by
    rw [LieGroups.homLieDifferential_comp j r hj hr]
    exact hri.comp hji
  have hS (Y Z : GroupLieAlgebra IB B) : S ⁅Y, Z⁆ = 0 := by
    change (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α)
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 ⁅Y, Z⁆) = 0
    rw [vectorCharacter_mfderiv_lie_eq_zero IB rb hrb hrbi logA hlog, map_zero]
  have hSCartan (Y : GroupLieAlgebra IB B) (hY : (LieGroups.homLieHom j hj) Y ∈ a) :
      S Y =
        LinearMap.trace ℝ (GroupLieAlgebra IB B) (LieAlgebra.ad ℝ (GroupLieAlgebra IB B) Y) := by
    change (∑ α ∈ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap), α)
      (mfderiv IB 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y) = _
    rw [hCartan Y hY, hsum,
      trace_ad_eq_sum_selected_roots a P (LieGroups.homLieHom j hj) hji hImage Y hY]
  exact realLieCharacter_eq_trace_ad_of_cartan_root_span (LieGroups.homLieHom j hj) hji a
    (fun α : P ↦ (rootSpace a α.1.1).toSubmodule)
    (fun α ↦ Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1.1)
    (fun α h ↦ a.isNonZero_coe_root α.1 (funext fun X ↦ LinearMap.congr_fun h X))
    (fun α X y hy ↦ IsKilling.lie_eq_smul_of_mem_rootSpace hy X)
    hImage S hS hSCartan Y

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized inducing actions at negative conjugate parameters
satisfy the mixed adjoint trace identity on the Borel Lie algebra.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem originalBorel_normalizedInducing_pair_eq_trace_ad
    {M W : Type*} [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (m : B →* M) (hm : Continuous m) (δ : Representation ℂ M W)
    (ν : A →ₗ[ℝ] ℂ) (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (v w : W) (Y : GroupLieAlgebra IB B) :
    let ν' := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
    let D (η : A →ₗ[ℝ] ℂ) (u : W) :=
      mfderiv IB 𝓘(ℝ, W) (fun p : B ↦
        normalizedInducingRepresentation m logA δ (positive.image fun α ↦
          (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap) η p u) 1 Y
    b (D ν v) w + b v (D ν' w) =
      (LinearMap.trace ℝ (GroupLieAlgebra IB B) (LieAlgebra.ad ℝ (GroupLieAlgebra IB B) Y) : ℂ) * b v w := by
  intro ν' D
  have he := normalizedInducingRepresentation_mfderiv_one_pair_negConj
    IB m logA δ (positive.image fun α ↦
      (Weight.toLinear ℝ a (GroupLieAlgebra IG G) α.1).comp c.symm.toLinearMap) ν hm hlog b v w Y
  dsimp only at he
  rw [originalBorel_logarithmic_root_sum_eq_trace_ad IB IG j hj hji r hr hri a positive c logA
    hlog hImage hCartan Y] at he
  exact he

end BorelTrace

end Langlands.RealCoveringGroups
