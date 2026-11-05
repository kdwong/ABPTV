import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothOneParameterSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations

/-!
# The actual Lie-group exponential

The home node is `unitary_shimura.lie_group_exponential`, in
`RepresentationTheory.RealCoveringGroups`.

The exponential is the value at one of the already constructed unique actual
smooth one-parameter subgroup. No curve or exponential is assumed. The
characterization, inversion, and naturality statements follow from actual
one-parameter subgroup uniqueness and the actual manifold chain rule.
Only smoothness along each line is asserted here; joint smoothness in the
Lie-algebra variable is not a conclusion of this file.

## Conversion glossary

The private `parameterCurve` chooses the existing unique curve from
`exists_unique_smooth_oneParameter`; its complete defining properties are
retained in `parameterCurve_spec`. It has the ordinary function type
`ℝ → G`, on the original group. No alternative Lie algebra or group is used.
Model-space-typed equalities record the existing tangent-coordinate
identifications under `0 * t = 0` and `γ 0 = 1`. In naturality,
`f.map_one` identifies the actual output tangent fibre at `f 1` with the
identity tangent fibre of the target group. The map used is literally
`mfderiv I J f 1`, not an independently supplied Lie action.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

private def parameterCurve (X : GroupLieAlgebra I G) : ℝ → G :=
  (exists_unique_smooth_oneParameter (I := I) X).exists.choose

private theorem parameterCurve_spec (X : GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (parameterCurve X) ∧ parameterCurve X 0 = 1 ∧
      (∀ s t : ℝ, parameterCurve X (s + t) = parameterCurve X s * parameterCurve X t) ∧
      mfderiv 𝓘(ℝ, ℝ) I (parameterCurve X) 0 (1 : ℝ) = X :=
  (exists_unique_smooth_oneParameter (I := I) X).exists.choose_spec

/-- The actual Lie-group exponential sends a tangent vector to the value at one of its unique constructed smooth one-parameter subgroup.

Blueprint: unitary_shimura.lie_group_exponential
-/
def lieGroupExp (X : GroupLieAlgebra I G) : G := parameterCurve X 1

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G] in
private theorem scaled_generator {γ : ℝ → G}
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ γ (s * t)) 0 (1 : ℝ))
      (t • mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) := by
  have hscale : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s * t) 0
      (t • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).mul_const t).hasMFDerivAt
  have hγ := (hs.mdifferentiableAt (x := (0 : ℝ) * t) (by simp)).hasMFDerivAt
  have hc := (hγ.comp 0 hscale).mfderiv
  have heval := congrArg (fun A ↦ A (1 : ℝ)) hc
  change @Eq E (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ γ (s * t)) 0 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I γ ((0 : ℝ) * t)
      ((t • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ))) at heval
  have hunit : (t • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = t := by
    change t * 1 = t
    exact mul_one t
  rw [hunit] at heval
  have hpoint : @Eq E (mfderiv 𝓘(ℝ, ℝ) I γ ((0 : ℝ) * t) t)
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 t) :=
    congrArg (fun r : ℝ ↦ mfderiv 𝓘(ℝ, ℝ) I γ r t) (zero_mul t)
  have hlin : @Eq E (mfderiv 𝓘(ℝ, ℝ) I γ 0 t)
      (t • mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) := by
    simpa only [smul_eq_mul, mul_one] using
      (mfderiv 𝓘(ℝ, ℝ) I γ 0).map_smul t (1 : ℝ)
  exact heval.trans (hpoint.trans hlin)

/-- Every actual smooth one-parameter subgroup is the exponential of the real scalar multiples of its actual tangent generator.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem oneParameter_eq_lieGroupExp {γ : ℝ → G}
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hm : ∀ s t : ℝ, γ (s + t) = γ s * γ t) (t : ℝ) :
    γ t = lieGroupExp (I := I) (t • mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) := by
  let X : GroupLieAlgebra I G := t • mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)
  have hc := parameterCurve_spec (I := I) X
  have hs' : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ ↦ γ (s * t)) :=
    hs.comp ((contDiff_id.mul contDiff_const).contMDiff)
  have h0' : (fun s : ℝ ↦ γ (s * t)) 0 = 1 := by simp only [zero_mul, h0]
  have hm' : ∀ s u : ℝ, γ ((s + u) * t) = γ (s * t) * γ (u * t) := by
    intro s u
    rw [add_mul, hm]
  have hd : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ γ (s * t)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I (parameterCurve X) 0 (1 : ℝ) :=
    (scaled_generator hs t).trans hc.2.2.2.symm
  have heq := smooth_oneParameter_eq_of_mfderiv_eq hs' hc.1 h0' hc.2.1 hm' hc.2.2.1 hd
  simpa only [one_mul, lieGroupExp] using congrFun heq (1 : ℝ)

private theorem parameterCurve_eq_exp_smul (X : GroupLieAlgebra I G) (t : ℝ) :
    parameterCurve X t = lieGroupExp (I := I) (t • X) := by
  have hs := parameterCurve_spec (I := I) X
  have h := oneParameter_eq_lieGroupExp hs.1 hs.2.1 hs.2.2.1 t
  rw [hs.2.2.2] at h
  exact h

/-- The exponential of the zero tangent vector is the identity of the original group.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem lieGroupExp_zero : lieGroupExp (I := I) (G := G) 0 = 1 := by
  have hs := parameterCurve_spec (I := I) (G := G) 0
  have hz : mfderiv 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ (1 : G)) 0 (1 : ℝ) =
      (0 : GroupLieAlgebra I G) := by
    rw [mfderiv_const]
    rfl
  have heq := smooth_oneParameter_eq_of_mfderiv_eq hs.1 contMDiff_const hs.2.1 rfl
    hs.2.2.1 (by intro s t; simp) (hs.2.2.2.trans hz.symm)
  exact congrFun heq (1 : ℝ)

/-- The exponential is smooth along the real line generated by each fixed actual tangent vector.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem contMDiff_lieGroupExp_smul (X : GroupLieAlgebra I G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ lieGroupExp (I := I) (t • X)) := by
  have heq : (fun t : ℝ ↦ lieGroupExp (I := I) (t • X)) = parameterCurve X := by
    ext t
    exact (parameterCurve_eq_exp_smul X t).symm
  rw [heq]
  exact (parameterCurve_spec X).1

/-- The exponential along a tangent line has its given generator as its
derivative at zero. -/
theorem mfderiv_lieGroupExp_smul_zero (X : GroupLieAlgebra I G) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ lieGroupExp (I := I) (t • X)) 0 (1 : ℝ) = X := by
  have he : (fun t : ℝ ↦ lieGroupExp (I := I) (t • X)) = parameterCurve X :=
    funext fun t ↦ (parameterCurve_eq_exp_smul X t).symm
  rw [he]
  exact (parameterCurve_spec X).2.2.2

/-- Along a single real tangent line, the exponential satisfies the one-parameter subgroup law.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem lieGroupExp_smul_add (X : GroupLieAlgebra I G) (s t : ℝ) :
    lieGroupExp (I := I) ((s + t) • X) =
      lieGroupExp (I := I) (s • X) * lieGroupExp (I := I) (t • X) := by
  rw [← parameterCurve_eq_exp_smul X (s + t), ← parameterCurve_eq_exp_smul X s,
    ← parameterCurve_eq_exp_smul X t]
  exact (parameterCurve_spec X).2.2.1 s t

/-- Negating the actual tangent vector gives the inverse exponential in the original group.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem lieGroupExp_neg (X : GroupLieAlgebra I G) :
    lieGroupExp (I := I) (-X) = (lieGroupExp (I := I) X)⁻¹ := by
  have hs := parameterCurve_spec (I := I) X
  have hi : parameterCurve X (-1) = (parameterCurve X 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hs.2.2.1, neg_add_cancel, hs.2.1]
  have heq := parameterCurve_eq_exp_smul (I := I) X (-1)
  rw [neg_one_smul] at heq
  exact heq.symm.trans hi

variable {F H' D : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [Group D] [TopologicalSpace D] [ChartedSpace H' D] [LieGroup J ∞ D]
  [BoundarylessManifold J D] [T2Space D]

/-- An actual smooth group homomorphism commutes with the canonical exponentials through its actual manifold derivative at the identity.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem lieGroupExp_naturality (f : G →* D) (hf : ContMDiff I J ∞ f)
    (X : GroupLieAlgebra I G) :
    f (lieGroupExp (I := I) X) = lieGroupExp (I := J) (mfderiv I J f (1 : G) X) := by
  have hs := parameterCurve_spec (I := I) X
  have h0 : (fun t : ℝ ↦ f (parameterCurve X t)) 0 = 1 := by simp only [hs.2.1, map_one]
  have hm : ∀ s t : ℝ, f (parameterCurve X (s + t)) =
      f (parameterCurve X s) * f (parameterCurve X t) := by
    intro s t
    rw [hs.2.2.1, map_mul]
  have hgen : @Eq F
      (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ f (parameterCurve X t)) 0 (1 : ℝ))
      (mfderiv I J f (1 : G) X) := by
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J) (0 : ℝ)
      (hf.mdifferentiableAt (x := parameterCurve X 0) (by simp))
      (hs.1.mdifferentiableAt (x := 0) (by simp))
    let Y : E := mfderiv 𝓘(ℝ, ℝ) I (parameterCurve X) 0 (1 : ℝ)
    have heval : @Eq F
        (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ f (parameterCurve X t)) 0 (1 : ℝ))
        (mfderiv I J f (parameterCurve X 0) Y) := congrArg (fun A ↦ A (1 : ℝ)) hc
    have hb : @Eq F (mfderiv I J f (parameterCurve X 0) Y) (mfderiv I J f (1 : G) Y) :=
      congrArg (fun g : G ↦ (mfderiv I J f g) Y) hs.2.1
    have hd : @Eq E Y X := hs.2.2.2
    have hlin : @Eq F (mfderiv I J f (1 : G) Y) (mfderiv I J f (1 : G) X) :=
      congrArg (fun Z : E ↦ mfderiv I J f (1 : G) Z) hd
    exact heval.trans (hb.trans hlin)
  have h := oneParameter_eq_lieGroupExp (I := J) (hf.comp hs.1) h0 hm (1 : ℝ)
  rw [one_smul] at h
  have hExp : lieGroupExp (I := J)
      (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ f (parameterCurve X t)) 0 (1 : ℝ)) =
      lieGroupExp (I := J) (mfderiv I J f (1 : G) X) :=
    congrArg (fun Y : F ↦ lieGroupExp (I := J) (G := D) Y) hgen
  exact h.trans hExp

set_option backward.isDefEq.respectTransparency false in
/-- A smooth endomorphism that fixes the kernel of a smooth character
fixes the kernel of its differential. -/
theorem mfderiv_eq_self_of_fixes_character_kernel
    (χ : G →* ℝˣ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (s : G →* G) (hs : ContMDiff I I ∞ s)
    (hfix : ∀ p, χ p = 1 → s p = p) (v : GroupLieAlgebra I G)
    (hv : @Eq ℝ (mfderiv I 𝓘(ℝ, ℝ) χ (1 : G) v) 0) :
    @Eq E (mfderiv I I s (1 : G) v) v := by
  let γ : ℝ → G := fun t ↦ lieGroupExp (I := I) (t • v)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_lieGroupExp_smul v
  have hγ0 : γ 0 = 1 := by simp only [γ, zero_smul, lieGroupExp_zero]
  have hdγ : @Eq E (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) v := mfderiv_lieGroupExp_smul_zero v
  have he : (s : G → G) ∘ γ = γ := by
    funext t
    apply hfix
    change χ (lieGroupExp (I := I) (t • v)) = 1
    rw [lieGroupExp_naturality χ hχ, map_smul]
    change lieGroupExp (I := 𝓘(ℝ, ℝ)) (t • (mfderiv I 𝓘(ℝ, ℝ) χ (1 : G) v : ℝ)) = 1
    rw [hv, smul_zero, lieGroupExp_zero]
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ)
    (hs.mdifferentiableAt (x := (1 : G)) (by simp)) (hγ.mdifferentiableAt (by simp)) hγ0 (1 : ℝ)
  change @Eq E (mfderiv 𝓘(ℝ, ℝ) I ((s : G → G) ∘ γ) 0 (1 : ℝ))
    (mfderiv I I s (1 : G) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) at hchain
  rw [he, hdγ] at hchain
  exact hchain.symm

section RootEndpoint

variable {B T FT HT FK HK : Type*} [Group B] [Group T] [TopologicalSpace T]
  [NormedAddCommGroup FT] [NormedSpace ℝ FT] [CompleteSpace FT]
  [TopologicalSpace HT] {IE : ModelWithCorners ℝ FT HT}
  [ChartedSpace HT T] [LieGroup IE ∞ T] [BoundarylessManifold IE T] [T2Space T]
  (C : RealCoveringGroup.AlgebraicDoubleCover B T) (K M : Subgroup B)
  [NormedAddCommGroup FK] [NormedSpace ℝ FK] [CompleteSpace FK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ FK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [BoundarylessManifold IK (C.preimage K)] [T2Space (C.preimage K)]

/-- The original prescribed root element is the exponential, in the original
total covering group, of pi times the actual image of its compact tangent
generator under the actual smooth subgroup inclusion.

Blueprint: unitary_shimura.lie_group_exponential
-/
theorem rootCoverElement_eq_lieGroupExp (γ : ℝ → C.preimage K)
    (hs : ContMDiff 𝓘(ℝ, ℝ) IK ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hι : ContMDiff IK IE ∞ (C.preimage K).subtype)
    (hm : ((γ Real.pi) : T) ∈ C.preimage M) :
    (rootCoverElement C K M γ hm : T) =
      lieGroupExp (I := IE) (Real.pi • mfderiv IK IE (C.preimage K).subtype
        (1 : C.preimage K) (rootCompactGenerator (I := IK) γ h0)) := by
  have hcompact : γ Real.pi = lieGroupExp (I := IK)
      (Real.pi • rootCompactGenerator (I := IK) γ h0) :=
    oneParameter_eq_lieGroupExp hs h0 hmul Real.pi
  have hmap := lieGroupExp_naturality (I := IK) (J := IE) (C.preimage K).subtype hι
    (Real.pi • rootCompactGenerator (I := IK) γ h0)
  have hlin : @Eq FT
      (mfderiv IK IE (C.preimage K).subtype (1 : C.preimage K)
        (Real.pi • rootCompactGenerator (I := IK) γ h0))
      (Real.pi • mfderiv IK IE (C.preimage K).subtype (1 : C.preimage K)
        (rootCompactGenerator (I := IK) γ h0)) :=
    (mfderiv IK IE (C.preimage K).subtype (1 : C.preimage K)).map_smul Real.pi
      (rootCompactGenerator (I := IK) γ h0)
  have hExp := congrArg (fun Z : FT ↦ lieGroupExp (I := IE) (G := T) Z) hlin
  have hvalue : (rootCoverElement C K M γ hm : T) =
      ((lieGroupExp (I := IK) (Real.pi • rootCompactGenerator (I := IK) γ h0) :
        C.preimage K) : T) :=
    congrArg (fun z : C.preimage K ↦ (z : T)) hcompact
  exact hvalue.trans (hmap.trans hExp)

end RootEndpoint

end Langlands.RealCoveringGroups
