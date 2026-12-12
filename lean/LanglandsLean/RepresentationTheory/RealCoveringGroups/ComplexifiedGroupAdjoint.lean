import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieRegularity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The smooth complexified adjoint representation

The group acts by the complexification of the differential of
conjugation. Smoothness follows by differentiating the smooth family of
conjugations at their common fixed point.

Home entry: `unitary_shimura.parabolic_compact_differential`.
-/

noncomputable section

open ChartedSpace
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- Each orbit of the actual adjoint action on the tangent space is smooth.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem contMDiff_lieAdjoint_apply (X : GroupLieAlgebra I G) :
    ContMDiff (M' := E) I 𝓘(ℝ, E) ∞ (fun g : G ↦ LieGroups.lieAdjoint (I := I) g X) := by
  let F (g x : G) := g * x * g⁻¹
  have hF : ContMDiff (I.prod I) I ∞ (Function.uncurry F) :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have hfixed : (fun g : G ↦ F g 1) = fun _ ↦ (1 : G) := by
    funext g
    simp [F]
  intro g
  let x : E := X
  have h := ContMDiffAt.mfderiv_apply (I := I) (I' := I) (J := I) (J' := I)
    (m := ∞) (x₀ := g) F (fun _ : G ↦ (1 : G)) id (fun _ : G ↦ x)
    hF.contMDiffAt contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  simp only [id_eq, hfixed] at h
  let d : G → E →L[ℝ] E := fun k ↦ mfderiv I I (F k) 1
  have he : (fun k : G ↦ inTangentCoordinates I I (fun _ : G ↦ (1 : G))
      (fun _ : G ↦ (1 : G)) d g k x) =
        (fun k : G ↦ (LieGroups.lieAdjoint (I := I) k X : E)) := by
    funext k
    rw [inTangentCoordinates_eq (fun _ : G ↦ (1 : G)) (fun _ : G ↦ (1 : G)) d
      (mem_chart_source H (1 : G)) (mem_chart_source H (1 : G))]
    simp only [ContinuousLinearMap.comp_apply,
      (tangentBundleCore I G).coordChange_self (achart H (1 : G)) 1
        (mem_achart_source H (1 : G))]
    rfl
  change ContMDiffAt I 𝓘(ℝ, E) ∞
    (fun k : G ↦ inTangentCoordinates I I (fun _ : G ↦ (1 : G))
      (fun _ : G ↦ (1 : G)) d g k x) g at h
  rw [he] at h
  exact h

variable {EK HK K : Type*} [Group K]

/-- The action on the complexified tangent space is the complexification
of the actual adjoint of the group homomorphism.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
def complexifiedGroupAdjoint (i : K →* G) :
    Representation ℂ K (ℂ ⊗[ℝ] GroupLieAlgebra I G) where
  toFun k := TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (LieGroups.lieAdjoint (I := I) (i k)).toLinearMap
  map_one' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    simp [LieGroups.lieAdjoint_one]
  map_mul' k l := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    simp [LieGroups.lieAdjoint_mul, Module.End.mul_apply]

@[simp]
theorem complexifiedGroupAdjoint_tmul (i : K →* G) (k : K)
    (z : ℂ) (X : GroupLieAlgebra I G) :
    complexifiedGroupAdjoint (I := I) i k (z ⊗ₜ[ℝ] X) =
      z ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (i k) X := rfl

section Bracket


set_option backward.isDefEq.respectTransparency false in
/-- Each operator of the complexified adjoint representation preserves the
complex Lie bracket.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem complexifiedGroupAdjoint_map_lie [CompleteSpace E] (i : K →* G) (k : K)
    (z w : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    complexifiedGroupAdjoint (I := I) i k ⁅z, w⁆ =
      ⁅complexifiedGroupAdjoint (I := I) i k z, complexifiedGroupAdjoint (I := I) i k w⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [zero_lie (L := ℂ ⊗[ℝ] GroupLieAlgebra I G) w, map_zero,
      zero_lie (L := ℂ ⊗[ℝ] GroupLieAlgebra I G) ((complexifiedGroupAdjoint (I := I) i k) w)]
  | add z z' hz hz' =>
      rw [add_lie z z' w, map_add, map_add, hz, hz']
      exact (add_lie ((complexifiedGroupAdjoint (I := I) i k) z) ((complexifiedGroupAdjoint (I := I) i k) z')
        ((complexifiedGroupAdjoint (I := I) i k) w)).symm
  | tmul a X =>
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero]
      exact (lie_zero (complexifiedGroupAdjoint (I := I) i k (a ⊗ₜ[ℝ] X))).symm
    | add w w' hw hw' =>
      rw [lie_add (a ⊗ₜ[ℝ] X) w w', map_add, map_add, hw, hw']
      exact (lie_add (complexifiedGroupAdjoint (I := I) i k (a ⊗ₜ[ℝ] X)) _ _).symm
    | tmul b Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, complexifiedGroupAdjoint_tmul,
        LieGroups.lieAdjoint_map_lie]

/-- The complexified adjoint operator is a Lie algebra automorphism.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
def complexifiedGroupAdjointLieEquiv [CompleteSpace E] (j : K →* G) (t : K) :
    (ℂ ⊗[ℝ] GroupLieAlgebra I G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
  let R := complexifiedGroupAdjoint (I := I) j
  { R t with
    invFun := R t⁻¹
    left_inv := fun x ↦ by
      change (R t⁻¹ * R t) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    right_inv := fun x ↦ by
      change (R t * R t⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    map_lie' := fun {x y} ↦ complexifiedGroupAdjoint_map_lie j t x y }

@[simp]
theorem complexifiedGroupAdjointLieEquiv_apply [CompleteSpace E] (j : K →* G) (t : K)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    complexifiedGroupAdjointLieEquiv (I := I) j t X = complexifiedGroupAdjoint (I := I) j t X :=
  rfl

end Bracket

variable [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]

/-- The complexified adjoint representation obtained by restricting along
a smooth homomorphism into the ambient group is smooth and finite dimensional.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem isSmoothFiniteRepresentation_complexifiedGroupAdjoint [FiniteDimensional ℝ E]
    (i : K →* G) (hi : ContMDiff IK I ∞ i) :
    ∃ h : Module.Finite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
      IsSmoothFiniteRepresentation (I := IK) h (complexifiedGroupAdjoint (I := I) i) := by
  let A := ℂ ⊗[ℝ] GroupLieAlgebra I G
  let : Module.Finite ℝ (GroupLieAlgebra I G) := (inferInstance : Module.Finite ℝ E)
  let h : Module.Finite ℂ A := inferInstance
  let := h
  let e := (Module.finBasis ℂ A).equivFun
  refine ⟨h, (isSmoothFiniteRepresentation_iff_contMDiff h
    (complexifiedGroupAdjoint (I := I) i) e).mpr ?_⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact contMDiff_const
  | add x y hx hy =>
    have he : (fun k : K ↦ e (complexifiedGroupAdjoint (I := I) i k (x + y))) =
        (fun k ↦ e (complexifiedGroupAdjoint (I := I) i k x)) +
          (fun k ↦ e (complexifiedGroupAdjoint (I := I) i k y)) := by
      funext k
      simp only [map_add, Pi.add_apply]
    rw [he]
    exact hx.add hy
  | tmul c X =>
    let T₀ : E →ₗ[ℝ] (Fin (Module.finrank ℂ A) → ℂ) :=
      (e.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ (GroupLieAlgebra I G) c)
    let T := T₀.toContinuousLinearMap
    have ha := (contMDiff_lieAdjoint_apply (I := I) X).comp hi
    have hc := T.contMDiff.comp ha
    change ContMDiff IK 𝓘(ℝ, _) ∞ (fun k ↦ e
      (c ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (i k) X)) at hc
    change ContMDiff IK 𝓘(ℝ, _) ∞ (fun k ↦ e
      (c ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (i k) X))
    exact hc

/-- The actual compact tangent inclusion intertwines the adjoint
representations before and after complexification.

Blueprint: unitary_shimura.parabolic_compact_differential
-/
theorem complexifiedGroupAdjoint_compact_tangent [LieGroup IK ∞ K]
    (i : K →* G) (hi : ContMDiff IK I ∞ i) (k : K) (X : GroupLieAlgebra IK K) :
    complexifiedGroupAdjoint (I := I) i k
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) i X) =
      1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) i
        (LieGroups.lieAdjoint (I := IK) k X) := by
  rw [complexifiedGroupAdjoint_tmul, LieGroups.homLieDifferential_adjoint i hi]

end Langlands.RealCoveringGroups
