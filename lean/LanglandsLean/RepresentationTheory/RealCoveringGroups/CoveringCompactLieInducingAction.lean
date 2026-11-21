import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedComplement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential

/-! # The differentiated compact inducing action -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E F HG HK G Ghat V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ E HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ F HK} [IK.Boundaryless]
  [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]

local instance compactInducingMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
omit [IK.Boundaryless] in
/-- The actual complexified differential identifies the compact Lie algebra
of the inverse image with the complexified fixed subalgebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_complexified_compact_differential_equiv
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (θ : MulAut G)
    [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]
    (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hC : IsCoveringMap (C.proj : Ghat → G))
    (hj : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype)) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let j := C.proj.comp K.subtype
    let k := complexifiedLieSubalgebra (fixedLieSubalgebra (mulAutDifferential θ hs hi))
    ∃ e : (ℂ ⊗[ℝ] GroupLieAlgebra IK K) ≃ₗ⁅ℂ⁆ k,
      ∀ (z : ℂ) (X : GroupLieAlgebra IK K),
        (e (z ⊗ₜ[ℝ] X) : ℂ ⊗[ℝ] GroupLieAlgebra IG G) =
          z ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X := by
  intro K j k
  let k₀ := fixedLieSubalgebra (mulAutDifferential θ hs hi)
  let d := LieGroups.homLieHom (I := IK) (J := IG) j hj
  have hrange : d.toLinearMap.range = k₀.toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hs hi hC hj
  let : Finite j.ker := preimage_proj_comp_ker_finite C (cartanFixedSubgroup θ)
  have hd : Function.Injective d := injective_mfderiv_of_finite_ker j hj
  let D : GroupLieAlgebra IK K →ₗ⁅ℝ⁆ k₀ :=
    { d.toLinearMap.codRestrict k₀.toSubmodule (fun X ↦ hrange ▸ ⟨X, rfl⟩) with
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }
  have hD : Function.Bijective D := ⟨fun _ _ h ↦ hd (congrArg Subtype.val h), by
    intro Y
    have hY : (Y : GroupLieAlgebra IG G) ∈ d.toLinearMap.range := hrange.symm ▸ Y.property
    obtain ⟨X, hX⟩ := hY
    exact ⟨X, Subtype.ext hX⟩⟩
  let e₀ : GroupLieAlgebra IK K ≃ₗ⁅ℝ⁆ k₀ :=
    { LinearEquiv.ofBijective D.toLinearMap hD with map_lie' := fun {X Y} ↦ D.map_lie X Y }
  let J : (ℂ ⊗[ℝ] k₀) ≃ₗ⁅ℂ⁆ k :=
    { submoduleBaseChangeEquiv (S := ℂ) k₀.toSubmodule with
      map_lie' := fun {X Y} ↦ Subtype.ext ((complexificationLieHom k₀.incl).map_lie X Y) }
  exact ⟨(complexificationLieEquiv e₀).trans J, fun z X ↦ by
    change (J (complexificationLieEquiv e₀ (z ⊗ₜ[ℝ] X)) : ℂ ⊗[ℝ] GroupLieAlgebra IG G) = _
    rw [complexificationLieEquiv_tmul]
    rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
omit [FiniteDimensional ℝ E] [BoundarylessManifold IG G] [T2Space G] in
/-- The differentiated compact type, transported by the covering
differential, is covariant for the original compact adjoint action.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem covering_compact_inducing_action_covariant
    {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    [ChartedSpace HK K] [LieGroup IK ∞ K] [BoundarylessManifold IK K]
    (j : K →* G) (hj : ContMDiff IK IG ∞ j)
    (k : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IG G))
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra IK K) ≃ₗ⁅ℂ⁆ k)
    (he : ∀ z X, (e (z ⊗ₜ[ℝ] X) : ℂ ⊗[ℝ] GroupLieAlgebra IG G) =
      z ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X)
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ) :
    let r := complexifiedGroupAdjoint (I := IG) j
    let d := (complexifiedFiniteRepresentationLieHom hV μ hμ).comp e.symm.toLieHom
    ∀ t (X Y : k) v, r t (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) =
      (Y : ℂ ⊗[ℝ] GroupLieAlgebra IG G) → μ t (d X v) = d Y (μ t v) := by
  intro r d t X Y v hY
  let w := complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) t)
  have hcov (z : ℂ ⊗[ℝ] GroupLieAlgebra IK K) :
      (e (w z) : ℂ ⊗[ℝ] GroupLieAlgebra IG G) = r t (e z : ℂ ⊗[ℝ] GroupLieAlgebra IG G) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero]
    | tmul c x =>
      rw [show w (c ⊗ₜ[ℝ] x) = c ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IK) t x from rfl]
      rw [he, he, complexifiedGroupAdjoint_tmul, LieGroups.homLieDifferential_adjoint j hj]
    | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy]
  have hYe : Y = e (w (e.symm X)) := by
    apply Subtype.ext
    rw [hcov, e.apply_symm_apply, hY]
  change μ t (complexifiedFiniteRepresentationDifferential hV μ hμ (e.symm X) v) =
    complexifiedFiniteRepresentationDifferential hV μ hμ (e.symm Y) (μ t v)
  rw [hYe, e.symm_apply_apply]
  exact (complexifiedFiniteRepresentationDifferential_lieAdjoint hV μ hμ t (e.symm X) v).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
omit [FiniteDimensional ℝ E] [BoundarylessManifold IG G] [T2Space G] in
/-- A compact intertwiner also intertwines the complexified inducing
Lie algebra action when the target has the prescribed compact differential.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem compact_intertwiner_intertwines_covering_inducing_action
    {K W : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    [ChartedSpace HK K] [LieGroup IK ∞ K] [BoundarylessManifold IK K]
    (j : K →* G)
    (k : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra IG G))
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra IK K) ≃ₗ⁅ℂ⁆ k)
    (he : ∀ z X, (e (z ⊗ₜ[ℝ] X) : ℂ ⊗[ℝ] GroupLieAlgebra IG G) =
      z ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X)
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := IK) hV μ)
    (τ : Representation ℂ K W) (l : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hτ : IsSmoothLocallyFinite (I := IK) τ)
    (hτd : ∀ (X : GroupLieAlgebra IK K) (w : W),
      smoothLocallyFiniteDifferential hτ X w =
        l (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X) w)
    (f : μ.IntertwiningMap τ) :
    let d := (complexifiedFiniteRepresentationLieHom hV μ hμ).comp e.symm.toLieHom
    ∀ (X : k) v, f (d X v) = l (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (f v) := by
  intro d X v
  obtain ⟨x, rfl⟩ := e.surjective X
  change f (complexifiedFiniteRepresentationDifferential hV μ hμ (e.symm (e x)) v) =
    l (e x : ℂ ⊗[ℝ] GroupLieAlgebra IG G) (f v)
  rw [e.symm_apply_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  | tmul c X =>
    rw [he, complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply, map_smul]
    have hc : c ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X =
        c • ((1 : ℂ) ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, LinearMap.smul_apply]
    rw [smoothLocallyFiniteDifferential_natural_of_finite hV hμ hτ f, hτd]
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, LinearMap.add_apply, hx, hy]

end Langlands.RealCoveringGroups
