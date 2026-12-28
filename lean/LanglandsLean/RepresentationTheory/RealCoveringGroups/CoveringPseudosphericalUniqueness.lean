import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteRepresentationAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalCentralGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedUniqueness
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacterLieEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionReparametrization

/-! # Uniqueness at fixed infinitesimal character -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open scoped ContDiff Manifold TensorProduct

variable {E F P G₀ G₁ K W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Group G₀] [TopologicalSpace G₀] [ChartedSpace E G₀] [LieGroup 𝓘(ℝ, E) ∞ G₀]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace F G₁] [LieGroup 𝓘(ℝ, F) ∞ G₁]
  [Group K] [TopologicalSpace K] [CompactSpace K]
  [ChartedSpace P K]
  [AddCommGroup W] [Module ℂ W]

local notation "I₀" => 𝓘(ℝ, E)
local notation "I₁" => 𝓘(ℝ, F)
local notation "Iₖ" => 𝓘(ℝ, P)
local notation "L₀" => GroupLieAlgebra I₀ G₀
local notation "L₁" => GroupLieAlgebra I₁ G₁

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A Harish-Chandra action transported along the differential of
a covering satisfies the adjoint and compact differential identities
for the composite homomorphism into the base group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem harishChandra_covering_transported_actions
    (q : G₀ →* G₁) (hq : ContMDiff I₀ I₁ ∞ q)
    (e : L₀ ≃ₗ⁅ℝ⁆ L₁)
    (he : ∀ X : L₀, e X = LieGroups.homLieDifferential (I := I₀) (J := I₁) q X)
    {i : K →* G₀} (D : ComplexifiedPair (IG := I₀) (IC := Iₖ) i)
    (π : Representation ℂ D.K W)
    (d : (ℂ ⊗[ℝ] L₀) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (h : IsGKModule D.pair π d)
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (hU : Module.Finite ℂ U) {μ : Representation ℂ K U}
    (hμ : IsSmoothFiniteRepresentation (I := Iₖ) hU μ)
    (f : μ.IntertwiningMap (π.comp D.r)) :
    let ρ := π.comp D.r
    let r := complexifiedGroupAdjoint (I := I₁) (q.comp i)
    let l := d.comp (complexificationLieEquiv e).symm.toLieHom
    (∀ t X w, ρ t (l X w) = l (r t X) (ρ t w)) ∧
    ∀ X u, f (finiteRepresentationDifferential hU μ hμ X u) =
      l (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₁) (q.comp i) X) (f u) := by
  intro ρ r l
  let c := complexificationLieEquiv e
  let s := complexifiedGroupAdjoint (I := I₀) i
  have hcov (t : K) (X : ℂ ⊗[ℝ] L₀) : c (s t X) = r t (c X) := by
    induction X using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z x =>
      rw [complexifiedGroupAdjoint_tmul, complexificationLieEquiv_tmul,
        complexificationLieEquiv_tmul, complexifiedGroupAdjoint_tmul, he, he]
      rw [LieGroups.homLieDifferential_adjoint q hq (i t)]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro t X w
    obtain ⟨Y, rfl⟩ := c.surjective X
    change ρ t (d (c.symm (c Y)) w) = d (c.symm (r t (c Y))) (ρ t w)
    rw [← hcov, c.symm_apply_apply, c.symm_apply_apply]
    have ht := h.2.1 (D.r t) Y w
    rw [D.adjoint] at ht
    exact ht
  · intro X u
    change f (finiteOrbitDerivative (I := Iₖ) hU μ u X) =
      d (c.symm (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₁) (q.comp i) X)) (f u)
    have hcomp : c (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₀) i X) =
        1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := Iₖ) (J := I₁) (q.comp i) X := by
      rw [complexificationLieEquiv_tmul, he, LieGroups.homLieDifferential_comp i q D.smooth_map hq]
      rfl
    rw [← hcomp, c.symm_apply_apply]
    exact D.finite_derivative h hU hμ f u X

end

section

open LieAlgebra
open scoped ContDiff Manifold TensorProduct

variable {E F HG HK G Ghat V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ E HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ F HK} [IK.Boundaryless]
  [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]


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
    (f : μ.IntertwiningMap τ)
    (hτd : ∀ X v, f (finiteRepresentationDifferential hV μ hμ X v) =
      l (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := IG) j X) (f v)) :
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
    rw [hτd]
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, LinearMap.add_apply, hx, hy]

end

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F T G Ghat V W₁ W₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [Group Ghat]

local notation "IG₀" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra IG₀ G
local notation "gC" => (ℂ ⊗[ℝ] L)
local notation "U" => UniversalEnvelopingAlgebra ℂ gC
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- At a fixed infinitesimal character, two irreducible joint modules
with the given pseudospherical compact type are jointly isomorphic.
The Lie actions are expressed in the Lie algebra of the base group.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointEquiv_of_covering_pseudospherical_type
    [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [TopologicalSpace Ghat] [T2Space Ghat]
    [ChartedSpace F (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, F) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (hC : IsCoveringMap (C.proj : Ghat → G))
    (hj : ContMDiff 𝓘(ℝ, F) IG₀ ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [ChartedSpace T (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, T) ∞ (borelThetaIntersection θ B)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hA : IsSubgroupLieAlgebra (I := IG₀) (IS := 𝓘(ℝ, T)) (borelThetaIntersection θ B) a)
    (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    {m : ℕ} (M : G →* (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hM : ContMDiff IG₀ 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ M)
    (hMi : Function.Injective M)
    (hMθ : ∀ t, (M (θ t) : Matrix (Fin m) (Fin m) ℝ) =
      (↑((M t)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (hreflect : ∀ α : a.root, ∃ t : C.preimage (cartanFixedSubgroup θ), ∀ X : a,
      LieGroups.lieAdjoint (I := IG₀) (C.proj (t : Ghat)) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L))
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance μ)
    (hμirr : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))))) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let j := C.proj.comp K.subtype
    let r := complexifiedGroupAdjoint (I := IG₀) j
    ∀ [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂]
      (π₁ : Representation ℂ K W₁) (l₁ : gC →ₗ⁅ℂ⁆ Module.End ℂ W₁)
      (π₂ : Representation ℂ K W₂) (l₂ : gC →ₗ⁅ℂ⁆ Module.End ℂ W₂)
      [IsSimpleModule (jointActionAlgebra π₁ l₁) W₁] [IsSimpleModule (jointActionAlgebra π₂ l₂) W₂],
      (∀ t X w, π₁ t (l₁ X w) = l₁ (r t X) (π₁ t w)) →
      (∀ t X w, π₂ t (l₂ X w) = l₂ (r t X) (π₂ t w)) →
      ∀ (f₁ : μ.IntertwiningMap π₁) (f₂ : μ.IntertwiningMap π₂),
        (∀ X v, f₁ (finiteRepresentationDifferential inferInstance μ hμ X v) =
          l₁ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := 𝓘(ℝ, F)) (J := IG₀) j X) (f₁ v)) →
        (∀ X v, f₂ (finiteRepresentationDifferential inferInstance μ hμ X v) =
          l₂ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := 𝓘(ℝ, F)) (J := IG₀) j X) (f₂ v)) →
          f₁ ≠ 0 → f₂ ≠ 0 →
          ∀ (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ),
            HasInfinitesimalCharacter l₁ χ → HasInfinitesimalCharacter l₂ χ →
            ∃ E : W₁ ≃ₗ[ℂ] W₂, (∀ t w, E (π₁ t w) = π₂ t (E w)) ∧
              ∀ X w, E (l₁ X w) = l₂ X (E w) := by
  intro K j r _ _ _ _ _ _ _ _ π₁ l₁ π₂ l₂ _ _ hcov₁ hcov₂ f₁ f₂ hd₁ hd₂
    hf₁ hf₂ χ hχ₁ hχ₂
  let k := complexifiedLieSubalgebra (fixedLieSubalgebra (mulAutDifferential θ hs hi))
  have hdiff := exists_complexified_compact_differential_equiv C θ hs hi hC hj
  let e := hdiff.choose
  have he := hdiff.choose_spec
  let d : k →ₗ⁅ℂ⁆ Module.End ℂ V :=
    (complexifiedFiniteRepresentationLieHom inferInstance μ hμ).comp e.symm.toLieHom
  have hcov := covering_compact_inducing_action_covariant j hj k e he inferInstance μ hμ
  have hcentral := exists_covering_pseudospherical_central_generation C B θ hs hi hθ hj
    a hA hcomm ha H hH hreg M hM hMi hMθ hreflect μ
      (smoothFiniteRepresentation_change_realScalars inferInstance μ hμ) hμirr d hcov
  let σ := hcentral.choose
  let ρ := hcentral.choose_spec.choose
  have hc := hcentral.choose_spec.choose_spec
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  exact exists_jointEquiv_of_compactLieInduced_central_generation
    k d μ r σ hc.1 ρ hc.2.1 hc.2.2.1 (isSemisimpleRepresentation_of_smoothLocallyFinite ρ hc.2.2.2.1)
    hc.2.2.2.2 π₁ l₁ π₂ l₂ hcov₁ hcov₂
    f₁ hf₁ f₂ hf₂
    (compact_intertwiner_intertwines_covering_inducing_action j k e he inferInstance μ hμ π₁ l₁ f₁ hd₁)
    (compact_intertwiner_intertwines_covering_inducing_action j k e he inferInstance μ hμ π₂ l₂ f₂ hd₂)
    χ hχ₁ hχ₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- Irreducible Harish-Chandra modules of the covering group which
contain the same pseudospherical compact type and have the same
infinitesimal character are jointly isomorphic.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_jointEquiv_of_covering_pseudospherical_harishChandra
    [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    {Ehat : Type*} [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [TopologicalSpace Ghat] [T2Space Ghat] [ChartedSpace Ehat Ghat]
    [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := IG₀) C)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, F) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
    (hj : ContMDiff 𝓘(ℝ, F) IG₀ ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [ChartedSpace T (borelThetaIntersection θ B)] [LieGroup 𝓘(ℝ, T) ∞ (borelThetaIntersection θ B)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hA : IsSubgroupLieAlgebra (I := IG₀) (IS := 𝓘(ℝ, T)) (borelThetaIntersection θ B) a)
    (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    {m : ℕ} (M : G →* (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hM : ContMDiff IG₀ 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ M)
    (hMi : Function.Injective M)
    (hMθ : ∀ t, (M (θ t) : Matrix (Fin m) (Fin m) ℝ) =
      (↑((M t)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (hreflect : ∀ α : a.root, ∃ t : C.preimage (cartanFixedSubgroup θ), ∀ X : a,
      LieGroups.lieAdjoint (I := IG₀) (C.proj (t : Ghat)) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L))
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance μ)
    (hμirr : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))))) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let ghat := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat
    ∀ (D : ComplexifiedPair (IG := 𝓘(ℝ, Ehat)) (IC := 𝓘(ℝ, F)) K.subtype)
      [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂]
      (π₁ : Representation ℂ D.K W₁) (d₁ : ghat →ₗ⁅ℂ⁆ Module.End ℂ W₁)
      (π₂ : Representation ℂ D.K W₂) (d₂ : ghat →ₗ⁅ℂ⁆ Module.End ℂ W₂)
      [IsSimpleModule (jointActionAlgebra π₁ d₁) W₁] [IsSimpleModule (jointActionAlgebra π₂ d₂) W₂],
      IsHarishChandraModule D.pair π₁ d₁ →
      IsHarishChandraModule D.pair π₂ d₂ →
      ∀ (f₁ : μ.IntertwiningMap (π₁.comp D.r)) (f₂ : μ.IntertwiningMap (π₂.comp D.r)),
        f₁ ≠ 0 → f₂ ≠ 0 →
        ∀ (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ ghat) →ₐ[ℂ] ℂ),
          HasInfinitesimalCharacter d₁ χ → HasInfinitesimalCharacter d₂ χ →
          ∃ J : W₁ ≃ₗ[ℂ] W₂, (∀ t w, J (π₁ t w) = π₂ t (J w)) ∧
            ∀ X w, J (d₁ X w) = d₂ X (J w) := by
  intro K ghat D _ _ _ _ _ _ _ _ τ₁ d₁ τ₂ d₂ hτ₁ hτ₂ h₁ h₂ f₁ f₂ hf₁ hf₂ χ hχ₁ hχ₂
  let π₁ := τ₁.comp D.r
  let π₂ := τ₂.comp D.r
  have hs₁ := (D.compact.dense.simple_iff h₁.1.1 d₁).mpr hτ₁
  have hs₂ := (D.compact.dense.simple_iff h₂.1.1 d₂).mpr hτ₂
  let dq := LieGroups.homLieHom (I := 𝓘(ℝ, Ehat)) (J := IG₀) C.proj hC.2
  let e := LieEquiv.ofBijective dq (hC.bijective_mfderiv 1)
  let c := complexificationLieEquiv e
  let l₁ := d₁.comp c.symm.toLieHom
  let l₂ := d₂.comp c.symm.toLieHom
  have hA₁ : jointActionAlgebra π₁ l₁ = jointActionAlgebra π₁ d₁ :=
    jointActionAlgebra_comp_eq_of_surjective π₁ d₁ (MonoidHom.id K)
      Function.surjective_id c.symm.toLieHom c.symm.surjective
  have hA₂ : jointActionAlgebra π₂ l₂ = jointActionAlgebra π₂ d₂ :=
    jointActionAlgebra_comp_eq_of_surjective π₂ d₂ (MonoidHom.id K)
      Function.surjective_id c.symm.toLieHom c.symm.surjective
  let : IsSimpleModule (jointActionAlgebra π₁ l₁) W₁ := by rw [hA₁]; exact hs₁
  let : IsSimpleModule (jointActionAlgebra π₂ l₂) W₂ := by rw [hA₂]; exact hs₂
  obtain ⟨hcov₁, hdiff₁⟩ := harishChandra_covering_transported_actions
    C.proj hC.2 e (fun _ ↦ rfl) D τ₁ d₁ h₁.1 inferInstance hμ f₁
  obtain ⟨hcov₂, hdiff₂⟩ := harishChandra_covering_transported_actions
    C.proj hC.2 e (fun _ ↦ rfl) D τ₂ d₂ h₂.1 inferInstance hμ f₂
  obtain ⟨J, hJK, hJL⟩ := exists_jointEquiv_of_covering_pseudospherical_type C B θ hs hi hθ hC.1 hj
    a hA hcomm ha H hH hreg M hM hMi hMθ hreflect μ hμ hμirr π₁ l₁ π₂ l₂
    hcov₁ hcov₂ f₁ f₂ hdiff₁ hdiff₂ hf₁ hf₂
    (χ.comp (envelopingCenterMapOfLieEquiv c.symm))
    (hχ₁.comp_lieEquiv c.symm) (hχ₂.comp_lieEquiv c.symm)
  let f : Representation.IntertwiningMap π₁ π₂ := ⟨J.toLinearMap, fun t ↦ LinearMap.ext (hJK t)⟩
  let FJ := D.compact.dense.intertwiningEquiv h₂.1.1 h₁.1.1 f
  refine ⟨J, fun k w ↦ FJ.isIntertwining _ _ k w, fun X w ↦ ?_⟩
  have hX := hJL (c X) w
  change J (d₁ (c.symm (c X)) w) = d₂ (c.symm (c X)) (J w) at hX
  simpa only [c.symm_apply_apply] using hX

end Langlands.RealCoveringGroups
