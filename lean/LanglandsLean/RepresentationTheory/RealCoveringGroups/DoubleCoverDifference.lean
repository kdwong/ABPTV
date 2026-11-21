import RealCoveringGroup.Groups.DoubleCover
import LieGroups.CoveringGroup
import Mathlib.Topology.Homotopy.Lifting

/-! # The difference of two central double covers -/

noncomputable section

open Set Topology unitInterval

namespace Langlands.RealCoveringGroups.DoubleCoverDifference

open RealCoveringGroup

variable {G E₁ E₂ : Type*} [Group G] [Group E₁] [Group E₂]
  (C₁ : AlgebraicDoubleCover G E₁) (C₂ : AlgebraicDoubleCover G E₂)

/-- The subgroup of the product consisting of pairs over the same base point. -/
def fiberProduct : Subgroup (E₁ × E₂) :=
  (C₁.proj.comp (MonoidHom.fst E₁ E₂)).eqLocus (C₂.proj.comp (MonoidHom.snd E₁ E₂))

local notation "P" => fiberProduct C₁ C₂

theorem mem_fiberProduct (x : E₁ × E₂) :
    x ∈ P ↔ C₁.proj x.1 = C₂.proj x.2 := Iff.rfl

private def projection : P →* G :=
  C₁.proj.comp ((MonoidHom.fst E₁ E₂).comp (fiberProduct C₁ C₂).subtype)

/-- The pair of the two nonidentity central scalars in the fibre product. -/
def diagonalInvolution : P :=
  ⟨(C₁.z, C₂.z), (mem_fiberProduct C₁ C₂ _).mpr (by simp)⟩

/-- The nonidentity scalar in the left factor. -/
def leftInvolution : P :=
  ⟨(C₁.z, 1), (mem_fiberProduct C₁ C₂ _).mpr (by simp)⟩

/-- The nonidentity scalar in the right factor. -/
def rightInvolution : P :=
  ⟨(1, C₂.z), (mem_fiberProduct C₁ C₂ _).mpr (by simp)⟩

private theorem diagonal_sq : diagonalInvolution C₁ C₂ * diagonalInvolution C₁ C₂ = 1 :=
  Subtype.ext (Prod.ext C₁.z_mul_z C₂.z_mul_z)

private theorem diagonal_inv : (diagonalInvolution C₁ C₂)⁻¹ = diagonalInvolution C₁ C₂ :=
  (eq_inv_of_mul_eq_one_left (diagonal_sq C₁ C₂)).symm

theorem left_mul_right :
    leftInvolution C₁ C₂ * rightInvolution C₁ C₂ = diagonalInvolution C₁ C₂ :=
  Subtype.ext (Prod.ext (mul_one _) (one_mul _))

/-- The diagonal subgroup of the product of the two covering kernels. -/
def diagonalKernel : Subgroup P where
  carrier := {x | x = 1 ∨ x = diagonalInvolution C₁ C₂}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [diagonal_sq]
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (diagonal_inv C₁ C₂)

private theorem diagonalKernel_le_center : diagonalKernel C₁ C₂ ≤ Subgroup.center P := by
  intro x hx
  rcases hx with rfl | rfl
  · exact (Subgroup.center P).one_mem
  · apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact Prod.ext (C₁.z_central y.val.1).symm (C₂.z_central y.val.2).symm

instance diagonalKernel_normal : (diagonalKernel C₁ C₂).Normal where
  conj_mem x hx y := by
    have hc := Subgroup.mem_center_iff.mp (diagonalKernel_le_center C₁ C₂ hx) y
    rwa [hc, mul_inv_cancel_right]

/-- Quotient of the fiber product by its diagonal subgroup of order two. -/
abbrev Carrier := P ⧸ diagonalKernel C₁ C₂

/-- The quotient map from the fiber product to the difference cover. -/
def quotientHom : P →* Carrier C₁ C₂ := QuotientGroup.mk' (diagonalKernel C₁ C₂)

private theorem diagonalKernel_le_ker : diagonalKernel C₁ C₂ ≤ (projection C₁ C₂).ker := by
  intro x hx
  rcases hx with rfl | rfl
  · exact map_one _
  · exact C₁.proj_z

private def quotientProjection : Carrier C₁ C₂ →* G :=
  QuotientGroup.lift _ (projection C₁ C₂) (diagonalKernel_le_ker C₁ C₂)

private theorem quotient_left_eq_right :
    quotientHom C₁ C₂ (leftInvolution C₁ C₂) =
      quotientHom C₁ C₂ (rightInvolution C₁ C₂) := by
  have hh : quotientHom C₁ C₂ (diagonalInvolution C₁ C₂) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
  have hleft : leftInvolution C₁ C₂ * leftInvolution C₁ C₂ = 1 :=
    Subtype.ext (Prod.ext C₁.z_mul_z (mul_one _))
  calc
    _ = quotientHom C₁ C₂ (leftInvolution C₁ C₂) *
        quotientHom C₁ C₂ (diagonalInvolution C₁ C₂) := by rw [hh, mul_one]
    _ = _ := by rw [← map_mul, ← left_mul_right, ← mul_assoc, hleft, one_mul]

/-- The difference of two central double covers, with the class of the
left kernel involution as the distinguished nonidentity kernel element. -/
def cover : AlgebraicDoubleCover G (Carrier C₁ C₂) where
  proj := quotientProjection C₁ C₂
  z := quotientHom C₁ C₂ (leftInvolution C₁ C₂)
  z_ne_one := by
    intro h
    rcases (QuotientGroup.eq_one_iff _).mp h with h | h
    · exact C₁.z_ne_one (congrArg (fun x : P ↦ x.val.1) h)
    · exact C₂.z_ne_one (congrArg (fun x : P ↦ x.val.2) h).symm
  z_mul_z := by
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Or.inl (Subtype.ext (Prod.ext C₁.z_mul_z (mul_one _))))
  z_central := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diagonalKernel C₁ C₂) x
    change quotientHom C₁ C₂ (leftInvolution C₁ C₂) * quotientHom C₁ C₂ y =
      quotientHom C₁ C₂ y * quotientHom C₁ C₂ (leftInvolution C₁ C₂)
    rw [← map_mul, ← map_mul]
    exact congrArg (quotientHom C₁ C₂)
      (Subtype.ext (Prod.ext (C₁.z_central _) ((one_mul _).trans (mul_one _).symm)))
  surjective := by
    intro g
    obtain ⟨x, hx⟩ := C₁.surjective g
    obtain ⟨y, hy⟩ := C₂.surjective g
    exact ⟨quotientHom C₁ C₂ ⟨(x, y), (mem_fiberProduct C₁ C₂ _).mpr (hx.trans hy.symm)⟩, hx⟩
  kernel_iff := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (diagonalKernel C₁ C₂) x
    change C₁.proj y.val.1 = 1 ↔
      quotientHom C₁ C₂ y = 1 ∨
        quotientHom C₁ C₂ y = quotientHom C₁ C₂ (leftInvolution C₁ C₂)
    constructor
    · intro h
      have h' : C₂.proj y.val.2 = 1 := ((mem_fiberProduct C₁ C₂ y.val).mp y.property).symm.trans h
      rcases (C₁.kernel_iff _).mp h with h₁ | h₁ <;>
        rcases (C₂.kernel_iff _).mp h' with h₂ | h₂
      · exact Or.inl ((QuotientGroup.eq_one_iff _).mpr (Or.inl (Subtype.ext (Prod.ext h₁ h₂))))
      · exact Or.inr ((congrArg (quotientHom C₁ C₂) (Subtype.ext (Prod.ext h₁ h₂) :
          y = rightInvolution C₁ C₂)).trans (quotient_left_eq_right C₁ C₂).symm)
      · exact Or.inr (congrArg (quotientHom C₁ C₂) (Subtype.ext (Prod.ext h₁ h₂)))
      · exact Or.inl ((QuotientGroup.eq_one_iff _).mpr (Or.inr (Subtype.ext (Prod.ext h₁ h₂))))
    · rintro (h | h)
      · exact (congrArg (quotientProjection C₁ C₂) h).trans (map_one _)
      · exact (congrArg (quotientProjection C₁ C₂) h).trans C₁.proj_z

@[simp] theorem cover_proj_quotientHom (x : P) :
    (cover C₁ C₂).proj (quotientHom C₁ C₂ x) = C₁.proj x.val.1 := rfl

private theorem finite_diagonalKernel : (diagonalKernel C₁ C₂ : Set P).Finite := by
  change ({1, diagonalInvolution C₁ C₂} : Set P).Finite
  exact Set.finite_insert.mpr (Set.finite_singleton _)

section Topology

variable [TopologicalSpace G] [TopologicalSpace E₁] [TopologicalSpace E₂]
  [IsTopologicalGroup E₁] [IsTopologicalGroup E₂] [T2Space E₁] [T2Space E₂]

omit [TopologicalSpace G] in
instance : T2Space (Carrier C₁ C₂) := by
  let : IsClosed (diagonalKernel C₁ C₂ : Set P) := (finite_diagonalKernel C₁ C₂).isClosed
  infer_instance

omit [IsTopologicalGroup E₁] [IsTopologicalGroup E₂] [T2Space E₁] [T2Space E₂] in
private theorem product_isLocalHomeomorph (h₁ : IsLocalHomeomorph (C₁.proj : E₁ → G))
    (h₂ : IsLocalHomeomorph (C₂.proj : E₂ → G)) :
    IsLocalHomeomorph (C₁.proj.prodMap C₂.proj : E₁ × E₂ → G × G) := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨e₁, he₁, h₁'⟩ := h₁ x.1
  obtain ⟨e₂, he₂, h₂'⟩ := h₂ x.2
  exact ⟨e₁.prod e₂, ⟨he₁, he₂⟩, fun y _ ↦ Prod.ext (congrFun h₁' y.1) (congrFun h₂' y.2)⟩

private def diagonalHomeomorph : diagonal G ≃ₜ G where
  toFun x := x.val.1
  invFun g := ⟨(g, g), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (show x.val.1 = x.val.2 from x.property))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_id).subtype_mk _

omit [T2Space E₁] [T2Space E₂] in
private theorem projection_isCoveringMap (h₁ : IsCoveringMap (C₁.proj : E₁ → G))
    (h₂ : IsCoveringMap (C₂.proj : E₂ → G)) : IsCoveringMap (projection C₁ C₂ : P → G) := by
  let f := C₁.proj.prodMap C₂.proj
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨a, ha⟩ := C₁.surjective x.1
    obtain ⟨b, hb⟩ := C₂.surjective x.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hp := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph f
    (product_isLocalHomeomorph C₁ C₂ h₁.isLocalHomeomorph h₂.isLocalHomeomorph) hf
  exact (hp.restrictPreimage (diagonal G)).homeomorph_comp diagonalHomeomorph

/-- The quotient by the diagonal subgroup is a covering homomorphism. -/
theorem isCoveringMap_cover (h₁ : IsCoveringMap (C₁.proj : E₁ → G))
    (h₂ : IsCoveringMap (C₂.proj : E₂ → G)) :
    IsCoveringMap ((cover C₁ C₂).proj : Carrier C₁ C₂ → G) := by
  let D := diagonalKernel C₁ C₂
  have hD : (D : Set P).Finite := finite_diagonalKernel C₁ C₂
  let : IsClosed (D : Set P) := hD.isClosed
  let q := quotientHom C₁ C₂
  have hq : IsCoveringMap (q : P → Carrier C₁ C₂) :=
    (D.isQuotientCoveringMap hD.isDiscrete).isCoveringMap
  let p := (cover C₁ C₂).proj
  have hpq : IsLocalHomeomorph (p ∘ q) :=
    (projection_isCoveringMap C₁ C₂ h₁ h₂).isLocalHomeomorph
  have hp := (hpq.isLocalHomeomorphOn (s := univ)).of_comp_right
    hq.isLocalHomeomorph.isLocalHomeomorphOn
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective D
  rw [image_univ, range_eq_univ.mpr hqs] at hp
  exact LieGroups.isCoveringMap_hom_of_isLocalHomeomorph p
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hp) (cover C₁ C₂).surjective

/-- A loop lifts closed in the difference cover if and only if it lifts
closed in both original covers or in neither. All lifts start at the identity. -/
theorem liftPath_returns_iff (h₁ : IsCoveringMap (C₁.proj : E₁ → G))
    (h₂ : IsCoveringMap (C₂.proj : E₂ → G))
    (γ : Path (1 : G) 1) :
    let Q := cover C₁ C₂
    let hQ := isCoveringMap_cover C₁ C₂ h₁ h₂
    (hQ.liftPath γ 1 (γ.source.trans Q.proj.map_one.symm) 1 = 1) ↔
      ((h₁.liftPath γ 1 (γ.source.trans C₁.proj.map_one.symm) 1 = 1) ↔
        (h₂.liftPath γ 1 (γ.source.trans C₂.proj.map_one.symm) 1 = 1)) := by
  let Q := cover C₁ C₂
  let hQ := isCoveringMap_cover C₁ C₂ h₁ h₂
  let b₁ := γ.source.trans C₁.proj.map_one.symm
  let b₂ := γ.source.trans C₂.proj.map_one.symm
  let Γ₁ := h₁.liftPath γ 1 b₁
  let Γ₂ := h₂.liftPath γ 1 b₂
  have hΓ₁ (t : I) : C₁.proj (Γ₁ t) = γ t := congrFun (h₁.liftPath_lifts γ 1 b₁) t
  have hΓ₂ (t : I) : C₂.proj (Γ₂ t) = γ t := congrFun (h₂.liftPath_lifts γ 1 b₂) t
  let Γ (t : I) : P := ⟨(Γ₁ t, Γ₂ t), (hΓ₁ t).trans (hΓ₂ t).symm⟩
  have hΓ : Continuous Γ := (Γ₁.continuous.prodMk Γ₂.continuous).subtype_mk _
  let q := quotientHom C₁ C₂
  let L : C(I, Carrier C₁ C₂) := ⟨q ∘ Γ, QuotientGroup.continuous_mk.comp hΓ⟩
  have hL : L = hQ.liftPath γ 1 (γ.source.trans Q.proj.map_one.symm) := by
    apply (hQ.eq_liftPath_iff' _).mpr
    refine ⟨funext hΓ₁, ?_⟩
    have hz : Γ 0 = 1 := Subtype.ext (Prod.ext (h₁.liftPath_zero γ 1 b₁)
      (h₂.liftPath_zero γ 1 b₂))
    change q (Γ 0) = 1
    rw [hz, map_one]
  change hQ.liftPath γ 1 (γ.source.trans Q.proj.map_one.symm) 1 = 1 ↔
    (Γ₁ 1 = 1 ↔ Γ₂ 1 = 1)
  rw [← hL]
  change quotientHom C₁ C₂ (Γ 1) = 1 ↔ (Γ₁ 1 = 1 ↔ Γ₂ 1 = 1)
  refine (QuotientGroup.eq_one_iff (Γ 1)).trans ?_
  change (Γ 1 = 1 ∨ Γ 1 = diagonalInvolution C₁ C₂) ↔ (Γ₁ 1 = 1 ↔ Γ₂ 1 = 1)
  have hx : C₁.proj (Γ₁ 1) = 1 := (hΓ₁ 1).trans γ.target
  have hy : C₂.proj (Γ₂ 1) = 1 := (hΓ₂ 1).trans γ.target
  constructor
  · rintro (h | h)
    · have h₁' : Γ₁ 1 = 1 := congrArg (fun x : P ↦ x.val.1) h
      have h₂' : Γ₂ 1 = 1 := congrArg (fun x : P ↦ x.val.2) h
      simp [h₁', h₂']
    · have h₁' : Γ₁ 1 = C₁.z := congrArg (fun x : P ↦ x.val.1) h
      have h₂' : Γ₂ 1 = C₂.z := congrArg (fun x : P ↦ x.val.2) h
      simp [h₁', h₂', C₁.z_ne_one, C₂.z_ne_one]
  · intro h
    rcases (C₁.kernel_iff _).mp hx with hx | hx
    · exact Or.inl (Subtype.ext (Prod.ext hx (h.mp hx)))
    · have hy' := ((C₂.kernel_iff _).mp hy).resolve_left
        (fun hy' ↦ C₁.z_ne_one (hx.symm.trans (h.mpr hy')))
      exact Or.inr (Subtype.ext (Prod.ext hx hy'))

/-- A central double cover of a path connected group is path connected
if its two points above the identity can be joined by a path.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem pathConnectedSpace_of_joined_kernel
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [PathConnectedSpace G] (C : AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G)) (hz : Joined (1 : E) C.z) :
    PathConnectedSpace E := by
  suffices h : ∀ x : E, Joined (1 : E) x from
    ⟨⟨1⟩, fun x y ↦ (h x).symm.trans (h y)⟩
  intro x
  let γ : Path (1 : G) (C.proj x) := PathConnectedSpace.somePath _ _
  let b := γ.source.trans C.proj.map_one.symm
  let Γ := hp.liftPath γ 1 b
  have hzero : Γ 0 = 1 := hp.liftPath_zero γ 1 b
  have hproj : C.proj (Γ 1) = C.proj x :=
    (congrFun (hp.liftPath_lifts γ 1 b) 1).trans γ.target
  rcases (C.same_fibre_iff _ _).mp hproj with hx | hx
  · exact ⟨⟨Γ, hzero, hx⟩⟩
  · apply hz.trans
    refine ⟨{ toFun := fun t ↦ C.z * Γ t
              continuous_toFun := continuous_const.mul Γ.continuous
              source' := by rw [hzero, mul_one]
              target' := by rw [hx, ← mul_assoc, C.z_mul_z, one_mul] }⟩

omit [Group G] in
/-- A covering of a locally path connected space is locally path connected. -/
theorem locallyPathConnectedSpace_of_cover [LocallyPathConnectedSpace G]
    {E : Type*} [TopologicalSpace E] {p : E → G} (hp : IsCoveringMap p) :
    LocallyPathConnectedSpace E := by
  choose e he _ using hp.isLocalHomeomorph
  let : ChartedSpace G E :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun x ↦ Set.mem_range_self x }
  exact ChartedSpace.locallyPathConnectedSpace G E

private theorem induced_range_mem_iff_liftPath_returns
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G))
    (γ : Path (1 : G) 1) :
    (Path.Homotopic.Quotient.mk γ : FundamentalGroup G 1) ∈
      (FundamentalGroup.mapOfEq ⟨C.proj, hp.continuous⟩ C.proj.map_one).range ↔
      hp.liftPath γ 1 (γ.source.trans C.proj.map_one.symm) 1 = 1 := by
  let q := LieGroups.isQuotientCoveringMap_hom_of_isLocalHomeomorph C.proj
    hp.isLocalHomeomorph C.surjective
  let e : C.proj ⁻¹' ({1} : Set G) := ⟨1, C.proj.map_one⟩
  rw [← q.ker_monodromyPerm e]
  change hp.monodromyPerm 1 (Path.Homotopic.Quotient.mk γ) = 1 ↔ _
  constructor
  · intro h
    exact congrArg Subtype.val (Equiv.congr_fun h e)
  · intro h
    have he : q.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e = e :=
      Subtype.ext h
    exact DFunLike.ext' ((q.monodromy_eq_id_iff e).mpr he)

omit [Group G] in
private theorem mapOfEq_eq_map {E : Type*} [TopologicalSpace E] (p : C(E, G)) (x : E) :
    FundamentalGroup.mapOfEq p (rfl : p x = p x) = FundamentalGroup.map p x := by
  ext γ
  exact (FundamentalGroup.mapOfEq_apply p rfl γ).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- If the difference cover is not path-connected, the two original
connected covers are isomorphic over the base. -/
theorem exists_equiv_of_not_pathConnected [PathConnectedSpace G] [LocallyPathConnectedSpace G]
    [ConnectedSpace E₁] [ConnectedSpace E₂]
    (h₁ : IsCoveringMap (C₁.proj : E₁ → G))
    (h₂ : IsCoveringMap (C₂.proj : E₂ → G))
    (hD : ¬ PathConnectedSpace (Carrier C₁ C₂)) :
    ∃ α : E₁ ≃ₜ* E₂, ∀ x, C₂.proj (α x) = C₁.proj x := by
  let Q := cover C₁ C₂
  let hQ := isCoveringMap_cover C₁ C₂ h₁ h₂
  have hclosed (γ : Path (1 : G) 1) :
      hQ.liftPath γ 1 (γ.source.trans Q.proj.map_one.symm) 1 = 1 := by
    let b := γ.source.trans Q.proj.map_one.symm
    let Γ := hQ.liftPath γ 1 b
    have he : Q.proj (Γ 1) = 1 :=
      (congrFun (hQ.liftPath_lifts γ 1 b) 1).trans γ.target
    rcases (Q.kernel_iff _).mp he with h | h
    · exact h
    · exact (hD (pathConnectedSpace_of_joined_kernel Q hQ
        ⟨⟨Γ, hQ.liftPath_zero γ 1 b, h⟩⟩)).elim
  let : LocallyPathConnectedSpace E₁ := locallyPathConnectedSpace_of_cover h₁
  let : LocallyPathConnectedSpace E₂ := locallyPathConnectedSpace_of_cover h₂
  let : PathConnectedSpace E₁ := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace E₂ := PathConnectedSpace.of_locallyPathConnectedSpace
  let p₁ : C(E₁, G) := ⟨C₁.proj, h₁.continuous⟩
  let p₂ : C(E₂, G) := ⟨C₂.proj, h₂.continuous⟩
  have hb₁ : p₁ 1 = 1 := C₁.proj.map_one
  have hb₂ : p₂ 1 = 1 := C₂.proj.map_one
  have hone : (FundamentalGroup.mapOfEq p₁ hb₁).range =
      (FundamentalGroup.mapOfEq p₂ hb₂).range := by
    apply Subgroup.ext
    intro g
    obtain ⟨γ⟩ := g
    change (Path.Homotopic.Quotient.mk γ : FundamentalGroup G 1) ∈
      (FundamentalGroup.mapOfEq p₁ hb₁).range ↔
      (Path.Homotopic.Quotient.mk γ : FundamentalGroup G 1) ∈
        (FundamentalGroup.mapOfEq p₂ hb₂).range
    exact (induced_range_mem_iff_liftPath_returns C₁ h₁ γ).trans
      (((liftPath_returns_iff C₁ C₂ h₁ h₂ γ).mp (hclosed γ)).trans
        (induced_range_mem_iff_liftPath_returns C₂ h₂ γ).symm)
  have hrange (b : G) (h₁b : p₁ 1 = b) (h₂b : p₂ 1 = b) :
      (FundamentalGroup.mapOfEq p₁ h₁b).range =
        (FundamentalGroup.mapOfEq p₂ h₂b).range := by
    have hb : 1 = b := hb₁.symm.trans h₁b
    cases hb
    exact hone
  have h₁₂ : (FundamentalGroup.map p₁ 1).range ≤
      (FundamentalGroup.mapOfEq p₂ (hb₂.trans hb₁.symm)).range := by
    rw [← mapOfEq_eq_map]
    exact (hrange _ rfl (hb₂.trans hb₁.symm)).le
  have h₂₁ : (FundamentalGroup.map p₂ 1).range ≤
      (FundamentalGroup.mapOfEq p₁ (hb₁.trans hb₂.symm)).range := by
    rw [← mapOfEq_eq_map]
    exact (hrange _ (hb₁.trans hb₂.symm) rfl).ge
  obtain ⟨F, ⟨hF₁, hF⟩, _⟩ :=
    h₂.existsUnique_continuousMap_lifts_of_range_le (hb₂.trans hb₁.symm) h₁₂
  obtain ⟨J, ⟨hJ₁, hJ⟩, _⟩ :=
    h₁.existsUnique_continuousMap_lifts_of_range_le (hb₁.trans hb₂.symm) h₂₁
  have hprojF (x : E₁) : C₂.proj (F x) = C₁.proj x := congrFun hF x
  have hprojJ (x : E₂) : C₁.proj (J x) = C₂.proj x := congrFun hJ x
  have hmul (x y : E₁) : F (x * y) = F x * F y := by
    have he := h₂.eq_of_comp_eq
      (g₁ := fun t : E₁ × E₁ ↦ F (t.1 * t.2))
      (g₂ := fun t : E₁ × E₁ ↦ F t.1 * F t.2)
      (F.continuous.comp continuous_mul)
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
      (funext fun t ↦ by simp [hprojF]) (1, 1) (by simp [hF₁])
    exact congrFun he (x, y)
  have hleft : J ∘ F = id := h₁.eq_of_comp_eq (J.continuous.comp F.continuous) continuous_id
    (funext fun x ↦ by simp [Function.comp_def, hprojJ, hprojF]) 1 (by simp [hF₁, hJ₁])
  have hright : F ∘ J = id := h₂.eq_of_comp_eq (F.continuous.comp J.continuous) continuous_id
    (funext fun x ↦ by simp [Function.comp_def, hprojJ, hprojF]) 1 (by simp [hF₁, hJ₁])
  exact ⟨{ toFun := F
           invFun := J
           left_inv := congrFun hleft
           right_inv := congrFun hright
           map_mul' := hmul
           continuous_toFun := F.continuous
           continuous_invFun := J.continuous }, hprojF⟩

/-- It suffices to compare the two monodromies on a family of based loops
that detects path-connectedness of the difference cover. -/
theorem exists_equiv_of_agrees_on_detecting_loops [PathConnectedSpace G] [LocallyPathConnectedSpace G]
    [ConnectedSpace E₁] [ConnectedSpace E₂]
    (h₁ : IsCoveringMap (C₁.proj : E₁ → G))
    (h₂ : IsCoveringMap (C₂.proj : E₂ → G))
    {J : Type*} (γ : J → Path (1 : G) 1)
    (hagree : ∀ i,
      (h₁.liftPath (γ i) 1 ((γ i).source.trans C₁.proj.map_one.symm) 1 = 1) ↔
        (h₂.liftPath (γ i) 1 ((γ i).source.trans C₂.proj.map_one.symm) 1 = 1))
    (hdetect : let Q := cover C₁ C₂
      let hQ := isCoveringMap_cover C₁ C₂ h₁ h₂
      PathConnectedSpace (Carrier C₁ C₂) →
        ∃ i, hQ.liftPath (γ i) 1 ((γ i).source.trans Q.proj.map_one.symm) 1 ≠ 1) :
    ∃ α : E₁ ≃ₜ* E₂, ∀ x, C₂.proj (α x) = C₁.proj x := by
  apply exists_equiv_of_not_pathConnected C₁ C₂ h₁ h₂
  intro hconn
  obtain ⟨i, hi⟩ := hdetect hconn
  exact hi ((liftPath_returns_iff C₁ C₂ h₁ h₂ (γ i)).mpr (hagree i))

end Topology

section Reparametrization

variable {E : Type*} [Group E] [TopologicalSpace G] [TopologicalSpace E]
  (C : AlgebraicDoubleCover G E) (f : G ≃ₜ* G)

/-- Compose the projection of a central double cover with a base
automorphism, retaining its total group and distinguished kernel element. -/
def reparametrize : AlgebraicDoubleCover G E where
  proj := f.toMulEquiv.toMonoidHom.comp C.proj
  z := C.z
  z_ne_one := C.z_ne_one
  z_mul_z := C.z_mul_z
  z_central := C.z_central
  surjective := f.surjective.comp C.surjective
  kernel_iff x := (show f (C.proj x) = 1 ↔ C.proj x = 1 from
    ⟨fun h ↦ f.injective (h.trans f.map_one.symm), fun h ↦ (congrArg f h).trans f.map_one⟩).trans
      (C.kernel_iff x)

theorem isCoveringMap_reparametrize (hp : IsCoveringMap (C.proj : E → G)) :
    IsCoveringMap ((reparametrize C f).proj : E → G) :=
  hp.homeomorph_comp f.toHomeomorph

/-- A comparison over the base of the original and reparametrized covers
gives the unique identity-preserving lift of the base automorphism. -/
theorem existsUnique_lift_of_comparison [PreconnectedSpace E]
    (hp : IsCoveringMap (C.proj : E → G))
    (hcompare : ∃ α : E ≃ₜ* E, ∀ x, C.proj (α x) = (reparametrize C f).proj x) :
    ∃! α : E ≃ₜ* E, ∀ x, C.proj (α x) = f (C.proj x) := by
  obtain ⟨α, hα⟩ := hcompare
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  have he : (β : E → E) = α := hp.eq_of_comp_eq β.continuous α.continuous
    (funext fun x ↦ (hβ x).trans (hα x).symm) 1 (by simp)
  ext x
  exact congrFun he x

end Reparametrization

/-- A family of loops with the same nontrivial monodromy in every connected
double cover determines the cover. Every automorphism of the base then has
a unique continuous group lift to the given connected double cover. -/
theorem existsUnique_lift_of_common_monodromy.{u, v, w}
    {G : Type u} [Group G] [TopologicalSpace G] [PathConnectedSpace G]
    [LocallyPathConnectedSpace G] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    (C : AlgebraicDoubleCover G E) (hp : IsCoveringMap (C.proj : E → G)) (f : G ≃ₜ* G)
    {J : Type w} (γ : J → Path (1 : G) 1) (returns : J → Prop)
    (hmon : ∀ {F : Type v} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      [T2Space F] [ConnectedSpace F]
      (D : AlgebraicDoubleCover G F) (hD : IsCoveringMap (D.proj : F → G)),
      (∃ i, ¬ returns i) ∧ ∀ i,
        hD.liftPath (γ i) 1 ((γ i).source.trans D.proj.map_one.symm) 1 = 1 ↔ returns i) :
    ∃! α : E ≃ₜ* E, ∀ x, C.proj (α x) = f (C.proj x) := by
  let C' := reparametrize C f
  let hp' := isCoveringMap_reparametrize C f hp
  apply existsUnique_lift_of_comparison C f hp
  apply exists_equiv_of_agrees_on_detecting_loops C' C hp' hp γ
  · intro i
    exact ((hmon C' hp').2 i).trans ((hmon C hp).2 i).symm
  · dsimp only
    intro hconn
    let : PathConnectedSpace (Carrier C' C) := hconn
    let Q := cover C' C
    let hQ := isCoveringMap_cover C' C hp' hp
    obtain ⟨⟨i, hi⟩, hreturns⟩ := hmon Q hQ
    exact ⟨i, fun h ↦ hi ((hreturns i).mp h)⟩

end Langlands.RealCoveringGroups.DoubleCoverDifference

