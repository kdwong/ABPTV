import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Topology.Homotopy.Lifting

/-! # Transport of normalized rotations under lifted automorphisms -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G E EG HG EK HK : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IG : ModelWithCorners ℝ EG HG} {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G]

local instance normalizerRotationMinSmoothness : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The action of a base automorphism on the upper-root exponential
determines the action of its lift on the normalized compact rotation,
provided the base automorphism commutes with the Cartan involution. -/
theorem lift_map_normalizedRootRotation_of_upper_root_action
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K : Subgroup G)
    [ChartedSpace HK (C.preimage K)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))
    (θ f : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hf : ContMDiff IG IG ∞ f) (hcomm : Function.Commute f θ)
    (α : E ≃ₜ* E) (hα : ∀ x, C.proj (α x) = f (C.proj x))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X))
    (r : ℝ → C.preimage K)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ r)
    (s : ℝ)
    (hupper : ∀ t : ℝ, f (lieGroupExp (I := IG) (t • φ sl2E)) =
      lieGroupExp (I := IG) ((s * t) • φ sl2E)) :
    ∀ t : ℝ, α (r t : E) = (r (s * t) : E) := by
  let X := φ sl2E
  let Z := normalizedRootGenerator φ
  let df := LieGroups.homLieDifferential (I := IG) (J := IG) f.toMonoidHom
  let dθ := mulAutDifferential θ hθ hθi
  have hnat (Y : GroupLieAlgebra IG G) :
      f (lieGroupExp (I := IG) Y) = lieGroupExp (I := IG) (df Y) :=
    lieGroupExp_naturality f.toMonoidHom hf Y
  have hX : df X = s • X := by
    have he :
        (fun t : ℝ ↦ lieGroupExp (I := IG) (t • df X)) =
          (fun t : ℝ ↦ lieGroupExp (I := IG) (t • (s • X))) := by
      funext t
      rw [← map_smul, ← hnat, ← mul_smul, mul_comm t s]
      exact hupper t
    have h := congrArg (fun u : ℝ → G ↦ mfderiv 𝓘(ℝ, ℝ) IG u 0 (1 : ℝ)) he
    rw [mfderiv_lieGroupExp_smul_zero, mfderiv_lieGroupExp_smul_zero] at h
    exact h
  have hdcomm (Y : GroupLieAlgebra IG G) : df (dθ Y) = dθ (df Y) := by
    have he : f.toMonoidHom.comp θ.toMonoidHom = θ.toMonoidHom.comp f.toMonoidHom :=
      MonoidHom.ext hcomm
    have h := congrArg (LieGroups.homLieDifferential (I := IG) (J := IG)) he
    rw [LieGroups.homLieDifferential_comp θ.toMonoidHom f.toMonoidHom hθ hf,
      LieGroups.homLieDifferential_comp f.toMonoidHom θ.toMonoidHom hf hθ] at h
    exact congrArg (fun D ↦ D Y) h
  have hF : dθ X = -(φ sl2F) := by
    simpa only [dθ, X, sl2NegativeTranspose_E, map_neg] using (hφ sl2E).symm
  have hZ : Z = X + dθ X := by
    rw [hF]
    exact (normalizedRootGenerator_eq φ).trans (sub_eq_add_neg _ _)
  have hdZ : df Z = s • Z := by
    rw [hZ, map_add, hdcomm, hX, map_smul, smul_add]
  let η (t : ℝ) := C.proj (r t : E)
  have hη : ContMDiff 𝓘(ℝ, ℝ) IG ∞ η := hi.comp hr.1
  have hη0 : η 0 = 1 := by simp only [η, hr.2.1, Subgroup.coe_one, map_one]
  have hηadd (u v : ℝ) : η (u + v) = η u * η v := by
    simp only [η, hr.2.2.1, Subgroup.coe_mul, map_mul]
  have hbase (t : ℝ) : η t = lieGroupExp (I := IG) (t • Z) :=
    (oneParameter_eq_lieGroupExp hη hη0 hηadd t).trans
      (congrArg (fun Y : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • Y)) hr.2.2.2)
  have hproj (t : ℝ) : C.proj (α (r t : E)) = C.proj (r (s * t) : E) := by
    rw [hα]
    change f (η t) = η (s * t)
    rw [hbase, hbase, hnat, map_smul, hdZ, ← mul_smul, mul_comm t s]
  have hcont : Continuous (fun t : ℝ ↦ (r t : E)) := continuous_subtype_val.comp hr.1.continuous
  have heq := hp.eq_of_comp_eq (α.continuous.comp hcont)
    (hcont.comp (continuous_const.mul continuous_id)) (funext hproj) (0 : ℝ)
    (by simp [hr.2.1])
  exact congrFun heq

end Langlands.RealCoveringGroups
