import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactGeneration

/-! # Restriction of pseudospherical compact types -/

noncomputable section

open CategoryTheory LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

section Rotations

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- The subgroup of elements intertwining a fixed linear map. -/
-- Deliberately unmarked: this subgroup collects the elements intertwining
-- the two actions through the specified linear map.
def linearIntertwiningSubgroup (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (F : V →ₗ[ℂ] W) : Subgroup K where
  carrier := {g | ∀ v, F (ρ g v) = σ g (F v)}
  one_mem' := fun v ↦ by simp only [map_one, Module.End.one_apply]
  mul_mem' := fun {a b} hx hy v ↦ by
    simp only [map_mul, Module.End.mul_apply]
    exact (hx (ρ b v)).trans (congrArg (σ a) (hy v))
  inv_mem' := fun {g} h v ↦ by
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, inv_mul_cancel,
      map_one, Module.End.one_apply] using (congrArg (σ g⁻¹) (h (ρ g⁻¹ v))).symm

/-- Intertwining the differentials of periodic generating rotations
implies intertwining the whole group action. -/
theorem intertwines_of_periodic_rotation_differentials
    {J : Type*} (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (rot : J → ℝ → K) (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (rot j))
    (h0 : ∀ j, rot j 0 = 1) (hmul : ∀ j s t, rot j (s + t) = rot j s * rot j t)
    (hperiod : ∀ j, rot j (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (F : V →ₗ[ℂ] W)
    (hD : ∀ j v, F (finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (rot j) (h0 j)) v) =
      finiteRepresentationDifferential hW σ hσ
        (rootCompactGenerator (I := I) (rot j) (h0 j)) (F v)) :
    ∀ g v, F (ρ g v) = σ g (F v) := by
  let H := linearIntertwiningSubgroup ρ σ F
  have hrot (j : J) (t : ℝ) : rot j t ∈ H := by
    let Z := rootCompactGenerator (I := I) (rot j) (h0 j)
    let Dρ := finiteRepresentationDifferential hV ρ hρ Z
    let Dσ := finiteRepresentationDifferential hW σ hσ Z
    have hspan : ⨆ z : ℂ, Dρ.eigenspace z = ⊤ :=
      iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ (rot j)
        (hs j) (h0 j) (hmul j) (4 * Real.pi) (by positivity) (hperiod j)
    let L := F.comp (ρ (rot j t)) - (σ (rot j t)).comp F
    have hker : (⨆ z : ℂ, Dρ.eigenspace z) ≤ LinearMap.ker L := by
      refine iSup_le fun z v hv ↦ ?_
      have hvρ : Dρ v = z • v := Module.End.mem_eigenspace_iff.mp hv
      have hvσ : Dσ (F v) = z • F v := by rw [← hD j, hvρ, map_smul]
      change F (ρ (rot j t) v) - σ (rot j t) (F v) = 0
      rw [oneParameter_apply_of_eigenvector hV ρ hρ _ (hs j) (h0 j) (hmul j) v z hvρ t,
        oneParameter_apply_of_eigenvector hW σ hσ _ (hs j) (h0 j) (hmul j) (F v) z hvσ t,
        map_smul, sub_self]
    intro v
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker (by rw [hspan]; exact Submodule.mem_top)))
  have hH : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) ≤ H :=
    (Subgroup.closure_le H).mpr (by rintro _ ⟨⟨j,t⟩, rfl⟩; exact hrot j t)
  intro g
  exact hH (by rw [hgen]; exact Subgroup.mem_top g)

/-- Intertwining the endpoints of generating periodic pseudospherical rotations
implies intertwining the two actions of the whole compact group.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
theorem intertwines_of_pseudospherical_rotation_endpoints
    {J : Type*} (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
    (rot : J → ℝ → K)
    (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (rot j)) (h0 : ∀ j, rot j 0 = 1)
    (hmul : ∀ j s t, rot j (s + t) = rot j s * rot j t)
    (hperiod : ∀ j, rot j (4 * Real.pi) = 1)
    (hρlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (rot j) (h0 j))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hσlevel : ∀ j z, (imaginaryFiniteRepresentationDifferential hW σ hσ
      (rootCompactGenerator (I := I) (rot j) (h0 j))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (F : V →ₗ[ℂ] W) (hends : ∀ j v, F (ρ (rot j Real.pi) v) = σ (rot j Real.pi) (F v)) :
    ∀ g v, F (ρ g v) = σ g (F v) := by
  apply intertwines_of_periodic_rotation_differentials hV hW ρ σ hρ hσ rot hs h0 hmul hperiod hgen F
  intro j v
  have hneg : rot j (-Real.pi) = (rot j Real.pi)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← hmul, neg_add_cancel, h0]
  have hneg' := (linearIntertwiningSubgroup ρ σ F).inv_mem (hends j)
  rw [← hneg] at hneg'
  change ∀ w, F (ρ (rot j (-Real.pi)) w) = σ (rot j (-Real.pi)) (F w) at hneg'
  rw [pseudospherical_rotation_differential hV ρ hρ _ (hs j) (h0 j) (hmul j) (hperiod j) (hρlevel j),
    pseudospherical_rotation_differential hW σ hσ _ (hs j) (h0 j) (hmul j) (hperiod j) (hσlevel j)]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, hends, hneg']

/-- Smooth compact actions of level at most one half on the same
carrier coincide if they have the same Cartan restriction and the
Cartan contains the half-turns of the generating rotations.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
theorem eq_of_pseudospherical_compact_restriction_eq_of_rotations
    {M J : Type*} [Group M] (i : M →* K) (hV : Module.Finite ℂ V)
    (ρ σ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hV σ)
    (rot : J → ℝ → K)
    (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (rot j)) (h₀ : ∀ j, rot j 0 = 1)
    (hmul : ∀ j s t, rot j (s + t) = rot j s * rot j t)
    (hper : ∀ j, rot j (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ rot p.1 p.2) = ⊤)
    (hρlevel : HasRepresentationLevelAtMost hV ρ hρ
      (fun j ↦ rootCompactGenerator (I := I) (rot j) (h₀ j)) (1 / 2))
    (hσlevel : HasRepresentationLevelAtMost hV σ hσ
      (fun j ↦ rootCompactGenerator (I := I) (rot j) (h₀ j)) (1 / 2))
    (m : J → M) (hm : ∀ j, i (m j) = rot j Real.pi) (hres : ρ.comp i = σ.comp i) : ρ = σ := by
  have hend (j : J) (v : V) : (LinearMap.id : V →ₗ[ℂ] V) (ρ (rot j Real.pi) v) =
      σ (rot j Real.pi) ((LinearMap.id : V →ₗ[ℂ] V) v) := by
    rw [← hm j]
    exact DFunLike.congr_fun (DFunLike.congr_fun hres (m j)) v
  apply MonoidHom.ext
  intro k
  exact LinearMap.ext (intertwines_of_pseudospherical_rotation_endpoints hV hV ρ σ hρ hσ rot
    hs h₀ hmul hper hρlevel.2 hσlevel.2 hgen LinearMap.id hend k)

end Rotations

section Normalized

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]] [PreconnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

variable [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {rot : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ rot)
  (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
  (hperiod : ∀ α, rot α (4 * Real.pi) = 1)

include hp hi ha hperiod in
/-- The restrictions of two smooth pseudospherical compact actions are
isomorphic if and only if the compact actions are isomorphic.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
theorem nonempty_pseudospherical_compact_equiv_iff
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K̃[C, θ] V) (σ : Representation ℂ K̃[C, θ] W)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := IK) hW σ)
    (hρlevel : HasRepresentationLevelAtMost hV ρ hρ (compactRootVectors hR) (1 / 2))
    (hσlevel : HasRepresentationLevelAtMost hW σ hσ (compactRootVectors hR) (1 / 2)) :
    Nonempty (Representation.Equiv ρ σ) ↔ Nonempty
      (Representation.Equiv (ρ.comp (coveredCartanInclusion hR)) (σ.comp (coveredCartanInclusion hR))) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦
      e.toIntertwiningMap.isIntertwining' (coveredCartanInclusion hR g))⟩
  · rintro ⟨e⟩
    have hgen : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ rot p.1 p.2) = ⊤ := by
      rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hi ha]
      apply SetLike.coe_injective
      exact PreconnectedSpace.connectedComponent_eq_univ _
    have hends (α : a.root) (v : V) : e (ρ (rot α Real.pi) v) = σ (rot α Real.pi) (e v) := by
      have hm : coveredCartanInclusion hR (prescribedRootElements hR α) = rot α Real.pi := Subtype.ext rfl
      have h := DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' (prescribedRootElements hR α)) v
      change e (ρ (coveredCartanInclusion hR (prescribedRootElements hR α)) v) =
        σ (coveredCartanInclusion hR (prescribedRootElements hR α)) (e v) at h
      rwa [hm] at h
    have he := intertwines_of_pseudospherical_rotation_endpoints hV hW ρ σ hρ hσ rot
      (fun α ↦ (hR.2.2.2.2.2 α).2.1.1) (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.1)
      (fun α ↦ (hR.2.2.2.2.2 α).2.1.2.2.1) hperiod hρlevel.2 hσlevel.2 hgen
      e.toLinearEquiv.toLinearMap hends
    exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ LinearMap.ext (he g))⟩

local instance {D : Type*} [Group D] (π : FDRep ℂ D) : Module ℝ π :=
  Module.restrictScalars ℝ ℂ π

local instance {D : Type*} [Group D] (π : FDRep ℂ D) : IsScalarTower ℝ ℂ π :=
  IsScalarTower.restrictScalars ℝ ℂ π

/-- The object property of being a smooth irreducible pseudospherical compact representation.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
def pseudosphericalCompactRepresentations : ObjectProperty (FDRep ℂ K̃[C, θ]) := fun τ ↦
  ∃ hs : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ τ) τ.ρ,
    Representation.IsIrreducible τ.ρ ∧
      HasRepresentationLevelAtMost _ τ.ρ hs (compactRootVectors hR) (1 / 2)

/-- The object property of being a pseudospherical representation of the covering Cartan.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
def pseudosphericalCartanRepresentations : ObjectProperty (FDRep ℂ (C.preimage M)) :=
  fun τ ↦ IsPseudosphericalMType hR τ.ρ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private def pseudosphericalCompactClassEquiv :
    Quotient (isIsomorphicSetoid (pseudosphericalCompactRepresentations hR).FullSubcategory) ≃
      {τ : CompactType (I := IK) (K := K̃[C, θ]) // IsPseudosphericalCompactType hR τ} := by
  let P := pseudosphericalCompactRepresentations hR
  let f (τ : P.FullSubcategory) : {x : CompactType (I := IK) (K := K̃[C, θ]) //
      IsPseudosphericalCompactType hR x} := by
    let hs := τ.property.choose
    let hirr := τ.property.choose_spec.1
    exact ⟨compactTypeMk τ.obj hs hirr,
      (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2) τ.obj hs hirr).mpr
        τ.property.choose_spec.2⟩
  let q : Quotient (isIsomorphicSetoid P.FullSubcategory) →
      {x : CompactType (I := IK) (K := K̃[C, θ]) // IsPseudosphericalCompactType hR x} :=
    Quotient.lift f fun τ υ ⟨e⟩ ↦ Subtype.ext
      ((compactTypeMk_eq_iff (I := IK) τ.obj υ.obj τ.property.choose τ.property.choose_spec.1
        υ.property.choose υ.property.choose_spec.1).mpr ⟨P.ι.mapIso e⟩)
  apply Equiv.ofBijective q
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro τ υ heq
    have he : (f τ).1 = (f υ).1 := congrArg Subtype.val heq
    obtain ⟨e⟩ := (compactTypeMk_eq_iff (I := IK) τ.obj υ.obj τ.property.choose τ.property.choose_spec.1
      υ.property.choose υ.property.choose_spec.1).mp he
    exact Quotient.sound ⟨P.isoMk e⟩
  · rintro ⟨x, hx⟩
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep x
    have hlev : HasRepresentationLevelAtMost _ τ.obj.ρ τ.property.1 (compactRootVectors hR) (1 / 2) :=
      (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2)
        τ.obj τ.property.1 τ.property.2).mp hx
    let υ : P.FullSubcategory := ⟨τ.obj, τ.property.1, τ.property.2, hlev⟩
    refine ⟨Quotient.mk _ υ, Subtype.ext ?_⟩
    exact (compactTypeMk_eq_iff (I := IK) τ.obj τ.obj υ.property.choose υ.property.choose_spec.1
      τ.property.1 τ.property.2).mpr ⟨Iso.refl _⟩

include hp hi ha hperiod in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Restriction is the bijection on pseudospherical isomorphism classes
once every pseudospherical Cartan representation has a compact extension.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
def pseudosphericalRestrictionEquiv
    (hex : ∀ π : FDRep ℂ (C.preimage M), IsPseudosphericalMType hR π.ρ →
      ∃ (μ : Representation ℂ K̃[C, θ] π)
        (hμ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ π) μ),
        μ.comp (coveredCartanInclusion hR) = π.ρ ∧ Representation.IsIrreducible μ ∧
          HasRepresentationLevelAtMost _ μ hμ (compactRootVectors hR) (1 / 2)) :
    {τ : CompactType (I := IK) (K := K̃[C, θ]) // IsPseudosphericalCompactType hR τ} ≃
      Quotient (isIsomorphicSetoid (pseudosphericalCartanRepresentations hR).FullSubcategory) := by
  let P := pseudosphericalCompactRepresentations hR
  let Q := pseudosphericalCartanRepresentations hR
  let R := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
  let r (τ : P.FullSubcategory) : Q.FullSubcategory := ⟨R.obj τ.obj, by
    obtain ⟨hs, hirr, hlev⟩ := τ.property
    let := hirr
    exact isPseudosphericalMType_comp_coveredCartanInclusion hR hp hi ha _ hperiod τ.obj.ρ hs hlev⟩
  let q : Quotient (isIsomorphicSetoid P.FullSubcategory) → Quotient (isIsomorphicSetoid Q.FullSubcategory) :=
    Quotient.lift (fun τ ↦ Quotient.mk _ (r τ)) fun τ υ ⟨e⟩ ↦
      Quotient.sound ⟨Q.isoMk (R.mapIso (P.ι.mapIso e))⟩
  refine (pseudosphericalCompactClassEquiv hR).symm.trans (Equiv.ofBijective q ?_)
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro τ υ heq
    have he : Quotient.mk (isIsomorphicSetoid Q.FullSubcategory) (r τ) = Quotient.mk _ (r υ) := heq
    obtain ⟨e⟩ := Quotient.exact he
    obtain ⟨hτ, _, hτlev⟩ := τ.property
    obtain ⟨hυ, _, hυlev⟩ := υ.property
    have h := (nonempty_pseudospherical_compact_equiv_iff hR hp hi ha hperiod _ _
      τ.obj.ρ υ.obj.ρ hτ hυ hτlev hυlev).mpr
      ⟨representationEquivOfFDRepIso (Q.ι.mapIso e)⟩
    obtain ⟨i⟩ := h
    exact Quotient.sound ⟨P.isoMk (fdRepIsoOfRepresentationEquiv i)⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro π
    obtain ⟨μ, hμ, hres, hirr, hlev⟩ := hex π.obj π.property
    let τ : P.FullSubcategory := ⟨FDRep.of μ, hμ, hirr, hlev⟩
    refine ⟨Quotient.mk _ τ, ?_⟩
    change Quotient.mk (isIsomorphicSetoid Q.FullSubcategory) (r τ) = Quotient.mk _ π
    have e : Representation.Equiv (r τ).obj.ρ π.obj.ρ := by
      refine Representation.Equiv.mk (LinearEquiv.refl ℂ π.obj) ?_
      intro g
      change (LinearMap.id : π.obj →ₗ[ℂ] π.obj) ∘ₗ (μ.comp (coveredCartanInclusion hR)) g =
        π.obj.ρ g ∘ₗ LinearMap.id
      rw [hres, LinearMap.id_comp, LinearMap.comp_id]
    exact Quotient.sound ⟨Q.isoMk (fdRepIsoOfRepresentationEquiv e)⟩

include hp hi ha hperiod in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- On a representative, the equivalence is the class of its restriction.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
theorem pseudosphericalRestrictionEquiv_apply_compactTypeMk
    (hex : ∀ π : FDRep ℂ (C.preimage M), IsPseudosphericalMType hR π.ρ →
      ∃ (μ : Representation ℂ K̃[C, θ] π)
        (hμ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ π) μ),
        μ.comp (coveredCartanInclusion hR) = π.ρ ∧ Representation.IsIrreducible μ ∧
          HasRepresentationLevelAtMost _ μ hμ (compactRootVectors hR) (1 / 2))
    (τ : (pseudosphericalCompactRepresentations hR).FullSubcategory) :
    let R := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
    ∃ hres : pseudosphericalCartanRepresentations hR (R.obj τ.obj),
      pseudosphericalRestrictionEquiv hR hp hi ha hperiod hex
        ⟨compactTypeMk τ.obj τ.property.choose τ.property.choose_spec.1,
          (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2)
            τ.obj τ.property.choose τ.property.choose_spec.1).mpr τ.property.choose_spec.2⟩ =
        Quotient.mk _ ⟨R.obj τ.obj, hres⟩ := by
  let R := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
  have hres : pseudosphericalCartanRepresentations hR (R.obj τ.obj) := by
    let := τ.property.choose_spec.1
    exact isPseudosphericalMType_comp_coveredCartanInclusion hR hp hi ha _ hperiod
      τ.obj.ρ τ.property.choose τ.property.choose_spec.2
  refine ⟨hres, ?_⟩
  change pseudosphericalRestrictionEquiv hR hp hi ha hperiod hex
    (pseudosphericalCompactClassEquiv hR (Quotient.mk _ τ)) = Quotient.mk _ ⟨R.obj τ.obj, hres⟩
  unfold pseudosphericalRestrictionEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The genuine irreducible pseudospherical compact representations.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
def genuinePseudosphericalCompactRepresentations : ObjectProperty (FDRep ℂ K̃[C, θ]) :=
  fun τ ↦ pseudosphericalCompactRepresentations hR τ ∧
    (preimageCover C (cartanFixedSubgroup θ)).IsGenuine τ.ρ

/-- The genuine irreducible pseudospherical representations of the covered Cartan.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
def genuinePseudosphericalCartanRepresentations : ObjectProperty (FDRep ℂ (C.preimage M)) :=
  fun τ ↦ pseudosphericalCartanRepresentations hR τ ∧ (preimageCover C M).IsGenuine τ.ρ

include hp hi ha hperiod in
/-- The restriction of a genuine pseudospherical compact representation
is a genuine pseudospherical Cartan representation.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
theorem genuinePseudosphericalCompactRepresentations_restrict
    (τ : FDRep ℂ K̃[C, θ]) (hτ : genuinePseudosphericalCompactRepresentations hR τ) :
    genuinePseudosphericalCartanRepresentations hR
      ((Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)).obj τ) := by
  obtain ⟨⟨hs, hirr, hlevel⟩, hg⟩ := hτ
  let := hirr
  refine ⟨isPseudosphericalMType_comp_coveredCartanInclusion hR hp hi ha _ hperiod τ.ρ hs hlevel, ?_⟩
  intro v
  exact hg v

include hp hi ha hperiod in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Restriction gives the bijection between the genuine compact and Cartan
classes when each genuine Cartan representation has its compact extension.

Blueprint: unitary_shimura.pseudospherical_restriction_classes
-/
theorem exists_genuine_pseudosphericalRestrictionEquiv
    (hex : ∀ π : FDRep ℂ (C.preimage M), genuinePseudosphericalCartanRepresentations hR π →
      ∃ (μ : Representation ℂ K̃[C, θ] π)
        (hμ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ π) μ),
        μ.comp (coveredCartanInclusion hR) = π.ρ ∧ Representation.IsIrreducible μ ∧
          HasRepresentationLevelAtMost _ μ hμ (compactRootVectors hR) (1 / 2)) :
    let P := genuinePseudosphericalCompactRepresentations hR
    let Q := genuinePseudosphericalCartanRepresentations hR
    let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
    ∃ e : Quotient (isIsomorphicSetoid P.FullSubcategory) ≃ Quotient (isIsomorphicSetoid Q.FullSubcategory),
      ∀ τ : P.FullSubcategory, ∃ hres : Q (res.obj τ.obj),
        e (Quotient.mk _ τ) = Quotient.mk _ ⟨res.obj τ.obj, hres⟩ := by
  classical
  intro P Q res
  have hr (τ : P.FullSubcategory) : Q (res.obj τ.obj) :=
    genuinePseudosphericalCompactRepresentations_restrict hR hp hi ha hperiod τ.obj τ.property
  let r (τ : P.FullSubcategory) : Q.FullSubcategory := ⟨res.obj τ.obj, hr τ⟩
  let q : Quotient (isIsomorphicSetoid P.FullSubcategory) →
      Quotient (isIsomorphicSetoid Q.FullSubcategory) :=
    Quotient.lift (fun τ ↦ Quotient.mk _ (r τ)) fun τ υ ⟨e⟩ ↦
      Quotient.sound ⟨Q.isoMk (res.mapIso (P.ι.mapIso e))⟩
  have hinj : Function.Injective q := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro τ υ heq
    have he : Quotient.mk (isIsomorphicSetoid Q.FullSubcategory) (r τ) =
        Quotient.mk _ (r υ) := heq
    obtain ⟨e⟩ := Quotient.exact he
    obtain ⟨hτ, _, hτlev⟩ := τ.property.1
    obtain ⟨hυ, _, hυlev⟩ := υ.property.1
    obtain ⟨i⟩ := (nonempty_pseudospherical_compact_equiv_iff hR hp hi ha hperiod _ _
      τ.obj.ρ υ.obj.ρ hτ hυ hτlev hυlev).mpr
      ⟨representationEquivOfFDRepIso (Q.ι.mapIso e)⟩
    exact Quotient.sound ⟨P.isoMk (fdRepIsoOfRepresentationEquiv i)⟩
  have hsurj : Function.Surjective q := by
    intro x
    refine Quotient.inductionOn x ?_
    intro π
    obtain ⟨μ, hμ, hres, hirr, hlev⟩ := hex π.obj π.property
    have hg : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ := by
      intro v
      exact (DFunLike.congr_fun (DFunLike.congr_fun hres (preimageCover C M).z) v).trans (π.property.2 v)
    let τ : P.FullSubcategory := ⟨FDRep.of μ, ⟨hμ, hirr, hlev⟩, hg⟩
    refine ⟨Quotient.mk _ τ, Quotient.sound ?_⟩
    have heq : (r τ).obj.ρ = π.obj.ρ := hres
    let e : Representation.Equiv (r τ).obj.ρ π.obj.ρ :=
      Representation.Equiv.mk (LinearEquiv.refl ℂ π.obj) (by rw [heq]; exact fun _ ↦ rfl)
    exact ⟨Q.isoMk (fdRepIsoOfRepresentationEquiv e)⟩
  exact ⟨Equiv.ofBijective q ⟨hinj, hsurj⟩, fun τ ↦ ⟨hr τ, rfl⟩⟩

end Normalized

end Langlands.RealCoveringGroups
