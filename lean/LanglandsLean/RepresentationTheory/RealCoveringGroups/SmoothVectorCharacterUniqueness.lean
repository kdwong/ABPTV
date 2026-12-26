import LieGroups.HomomorphismLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteInducingComponents
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Actual differentials determine the original smooth vector characters

The original character on an original exponential line is a continuous
additive map on the real line. Its real linearity and the actual chain
rule give its exponential value from its actual differential.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups


section VectorLieGroup

local notation "Chart" E:arg => 𝓘(ℝ, E)

/-- The self chart of the real vector space, with its additive group written
multiplicatively. -/
abbrev realVectorGroupChartedSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ChartedSpace V (Multiplicative V) :=
  inferInstanceAs (ChartedSpace V V)

attribute [local instance] realVectorGroupChartedSpace

/-- Addition and negation in the real vector space give the Lie group
operations in multiplicative notation. -/
theorem realVectorGroupLieGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    LieGroup (Chart V) ∞ (Multiplicative V) :=
  { toContMDiffMul :=
      { toIsManifold := inferInstanceAs (IsManifold (Chart V) ∞ V)
        contMDiff_mul := by
          change ContMDiff ((Chart V).prod (Chart V)) (Chart V) ∞
            (fun x : V × V ↦ x.1 + x.2)
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact (contDiff_fst.add contDiff_snd).contMDiff }
    contMDiff_inv := show ContMDiff (Chart V) (Chart V) ∞ (fun x : V ↦ -x) from
      contDiff_neg.contMDiff }

attribute [local instance] realVectorGroupLieGroup

/-- The Lie algebra of a real vector group has zero bracket.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem realVectorGroup_isLieAbelian (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] : IsLieAbelian (GroupLieAlgebra (Chart V) (Multiplicative V)) := by
  constructor
  intro x y
  let inv : Multiplicative V →* Multiplicative V := invMonoidHom
  let d := LieGroups.homLieHom (I := Chart V) (J := Chart V) inv (contMDiff_inv (Chart V) ∞)
  have h := d.map_lie x y
  have hd (z : GroupLieAlgebra (Chart V) (Multiplicative V)) : d z = -z :=
    GroupLieAlgebra.mfderiv_inv_one_apply z
  rw [hd ⁅x, y⁆, hd x, hd y, neg_lie, lie_neg, neg_neg] at h
  have htwo : (2 : ℝ) • ⁅x, y⁆ = 0 := by
    rw [two_smul]
    exact (congrArg (⁅x, y⁆ + ·) h.symm).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

end VectorLieGroup

variable {E H G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency false in
/-- The value of an original smooth vector character at each original
exponential is its actual manifold differential at the identity.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem vectorCharacter_lieGroupExp_eq_mfderiv
    (f : G →* Multiplicative V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun g ↦ (f g).toAdd))
    (X : GroupLieAlgebra I G) :
    (f (lieGroupExp (I := I) X)).toAdd =
      mfderiv I 𝓘(ℝ, V) (fun g ↦ (f g).toAdd) 1 X := by
  let γ (t : ℝ) : V := (f (lieGroupExp (I := I) (t • X))).toAdd
  let A : ℝ →+ V :=
    { toFun := γ
      map_zero' := by simp only [γ, zero_smul, lieGroupExp_zero, map_one, toAdd_one]
      map_add' := fun s t ↦ by
        simp only [γ, lieGroupExp_smul_add, map_mul, toAdd_mul] }
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ :=
    hf.comp (contMDiff_lieGroupExp_smul X)
  let T : ℝ →ₗ[ℝ] V := A.toRealLinearMap hγ.continuous
  have hT : (fun t : ℝ ↦ T t) = γ := rfl
  have hdT : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ 0 (1 : ℝ) = T 1 := by
    rw [← hT]
    exact congrArg (fun D : ℝ →L[ℝ] V ↦ D 1)
      (T.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv)
  have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, V))
    (0 : ℝ) (hf.mdifferentiableAt (by simp))
      ((contMDiff_lieGroupExp_smul X).mdifferentiableAt (by simp))
  have hd := congrArg (fun D : ℝ →L[ℝ] V ↦ D 1) hchain
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ 0 1 = _ at hd
  have hdC := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ 0)) hd
  change mvfderiv 𝓘(ℝ, ℝ) γ 0 1 =
    mvfderiv I (fun g ↦ (f g).toAdd) (lieGroupExp (I := I) (0 • X))
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ lieGroupExp (I := I) (t • X)) 0 1) at hdC
  have hdTc := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ 0)) hdT
  change mvfderiv 𝓘(ℝ, ℝ) γ 0 1 = T 1 at hdTc
  rw [hdTc, mfderiv_lieGroupExp_smul_zero, zero_smul, lieGroupExp_zero] at hdC
  change T 1 = mfderiv I 𝓘(ℝ, V) (fun g ↦ (f g).toAdd) 1 X at hdC
  have hT1 : T 1 = γ 1 := congrFun hT (1 : ℝ)
  simpa only [γ, one_smul] using hT1.symm.trans hdC

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the two actual original differentials gives equality
of the original smooth characters on all original finite components.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem smooth_vectorCharacter_eq_of_mfderiv_eq
    [IsTopologicalGroup G]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (f g : G →* Multiplicative V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun x ↦ (f x).toAdd))
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ (fun x ↦ (g x).toAdd))
    (hd : mfderiv I 𝓘(ℝ, V) (fun x ↦ (f x).toAdd) 1 =
      mfderiv I 𝓘(ℝ, V) (fun x ↦ (g x).toAdd) 1) : f = g := by
  apply vectorCharacter_eq_of_equal_on_exponentials_of_finite_components I f g
  intro X
  apply Multiplicative.toAdd.injective
  rw [vectorCharacter_lieGroupExp_eq_mfderiv I f hf,
    vectorCharacter_lieGroupExp_eq_mfderiv I g hg, hd]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original logarithms agree in the specified full target
coordinates when their actual coordinate differentials agree.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem smooth_vectorCharacter_coordinates_eq_of_mfderiv_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [IsTopologicalGroup G]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
    (f : G →* Multiplicative V) (g : G →* Multiplicative W)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun x ↦ (f x).toAdd))
    (hg : ContMDiff I 𝓘(ℝ, W) ∞ (fun x ↦ (g x).toAdd))
    (e : W ≃L[ℝ] V)
    (hd : mfderiv I 𝓘(ℝ, V) (fun x ↦ (f x).toAdd) 1 =
      e.toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, W) (fun x ↦ (g x).toAdd) 1)) :
    ∀ x : G, (f x).toAdd = e (g x).toAdd := by
  let c : Multiplicative W →* Multiplicative V :=
    e.toLinearEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
  have hcg : ContMDiff I 𝓘(ℝ, V) ∞ (fun x ↦ ((c.comp g) x).toAdd) :=
    e.contDiff.contMDiff.comp hg
  have hderiv : mfderiv I 𝓘(ℝ, V) (fun x ↦ ((c.comp g) x).toAdd) 1 =
      e.toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, W) (fun x ↦ (g x).toAdd) 1) := by
    exact (e.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp (1 : G)
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have heq := smooth_vectorCharacter_eq_of_mfderiv_eq I f (c.comp g) hf hcg
    (hd.trans hderiv.symm)
  intro x
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun heq x)

end Langlands.RealCoveringGroups
