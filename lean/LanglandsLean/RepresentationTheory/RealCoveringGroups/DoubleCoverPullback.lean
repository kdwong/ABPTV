import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LieGroups.CoveringGroup

/-! # Pullback of a central double cover along a group homomorphism -/

namespace Langlands.RealCoveringGroups

open RealCoveringGroup

variable {H G V : Type*} [Group H] [Group G] [Group V]
  (C : AlgebraicDoubleCover G V) (f : H →* G)

/-- The fibre product of the covering projection with a homomorphism.

Blueprint: unitary_shimura.central_double_cover_definition
-/
def doubleCoverPullbackSubgroup : Subgroup (H × V) where
  carrier := {x | f x.1 = C.proj x.2}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change f x.1 = C.proj x.2 at hx
    change f y.1 = C.proj y.2 at hy
    change f (x.1 * y.1) = C.proj (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' {x} hx := by
    change f x.1 = C.proj x.2 at hx
    change f x.1⁻¹ = C.proj x.2⁻¹
    rw [map_inv, map_inv, hx]

local notation "P" => doubleCoverPullbackSubgroup C f

/-- The pullback cover has the same distinguished central involution
in its second coordinate.

Blueprint: unitary_shimura.central_double_cover_definition
-/
def doubleCoverPullback : AlgebraicDoubleCover H P where
  proj := (MonoidHom.fst H V).comp (P).subtype
  z := ⟨(1, C.z), by change f 1 = C.proj C.z; rw [map_one, C.proj_z]⟩
  z_ne_one := fun h ↦ C.z_ne_one (congrArg (fun x : P ↦ x.val.2) h)
  z_mul_z := Subtype.ext (Prod.ext (one_mul _) C.z_mul_z)
  z_central x := Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (C.z_central x.val.2))
  surjective x := by
    obtain ⟨y, hy⟩ := C.surjective (f x)
    exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
  kernel_iff x := by
    change x.val.1 = 1 ↔ _
    constructor
    · intro hx
      have hz : C.proj x.val.2 = 1 := by
        have h : f x.val.1 = C.proj x.val.2 := x.property
        rw [← h, hx, map_one]
      rcases (C.kernel_iff x.val.2).mp hz with h | h
      · exact Or.inl (Subtype.ext (Prod.ext hx h))
      · exact Or.inr (Subtype.ext (Prod.ext hx h))
    · rintro (h | h) <;> exact congrArg (fun y : P ↦ y.val.1) h

/-- Projection of the pullback to the original covering group.

Blueprint: unitary_shimura.central_double_cover_definition
-/
def doubleCoverPullbackToTotal : P →* V :=
  (MonoidHom.snd H V).comp (P).subtype

/-- The pullback projections give the commutative square of group homomorphisms.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem doubleCoverPullback_commutes :
    C.proj.comp (doubleCoverPullbackToTotal C f) = f.comp (doubleCoverPullback C f).proj := by
  apply MonoidHom.ext
  intro x
  exact (show f x.val.1 = C.proj x.val.2 from x.property).symm

/-- An automorphism of the factor over conjugation on the ambient
base lifts to the pullback by conjugation in the original cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def doubleCoverPullbackContinuousMulEquivOfConj
    [TopologicalSpace H] [TopologicalSpace V] [IsTopologicalGroup V]
    (u : V) (a : H ≃ₜ* H)
    (ha : ∀ x, f (a x) = C.proj u * f x * (C.proj u)⁻¹) :
    P ≃ₜ* P := by
  have ha' (x : H) : f (a.symm x) = (C.proj u)⁻¹ * f x * C.proj u := by
    have h := ha (a.symm x)
    rw [a.apply_symm_apply] at h
    rw [h]
    simp [mul_assoc]
  let c := MulAut.conj u
  let c' := MulAut.conj u⁻¹
  let t (x : P) : P := ⟨(a x.val.1, c x.val.2), by
    change f (a x.val.1) = C.proj (u * x.val.2 * u⁻¹)
    rw [ha, map_mul, map_mul, map_inv, show f x.val.1 = C.proj x.val.2 from x.property]⟩
  let t' (x : P) : P := ⟨(a.symm x.val.1, c' x.val.2), by
    change f (a.symm x.val.1) = C.proj (u⁻¹ * x.val.2 * (u⁻¹)⁻¹)
    rw [ha', inv_inv, map_mul, map_mul, map_inv, show f x.val.1 = C.proj x.val.2 from x.property]⟩
  have h₁ : Continuous (fun x : P ↦ x.val.1) := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun x : P ↦ x.val.2) := continuous_snd.comp continuous_subtype_val
  refine
    { toFun := t
      invFun := t'
      map_mul' := fun x y ↦ Subtype.ext (Prod.ext (a.map_mul _ _) (c.map_mul _ _))
      left_inv := fun x ↦ Subtype.ext (Prod.ext (a.symm_apply_apply x.val.1) ?_)
      right_inv := fun x ↦ Subtype.ext (Prod.ext (a.apply_symm_apply x.val.1) ?_)
      continuous_toFun := ((a.continuous.comp h₁).prodMk ?_).subtype_mk _
      continuous_invFun := ((a.symm.continuous.comp h₁).prodMk ?_).subtype_mk _ }
  · change u⁻¹ * (u * x.val.2 * u⁻¹) * (u⁻¹)⁻¹ = x.val.2
    simp [mul_assoc]
  · change u * (u⁻¹ * x.val.2 * (u⁻¹)⁻¹) * u⁻¹ = x.val.2
    simp [mul_assoc]
  · change Continuous (fun x : P ↦ u * x.val.2 * u⁻¹)
    exact (continuous_const.mul h₂).mul continuous_const
  · change Continuous (fun x : P ↦ u⁻¹ * x.val.2 * (u⁻¹)⁻¹)
    exact (continuous_const.mul h₂).mul continuous_const

/-- The pullback conjugation preserves the distinguished involution. -/
theorem doubleCoverPullbackContinuousMulEquivOfConj_z
    [TopologicalSpace H] [TopologicalSpace V] [IsTopologicalGroup V]
    (u : V) (a : H ≃ₜ* H)
    (ha : ∀ x, f (a x) = C.proj u * f x * (C.proj u)⁻¹) :
    doubleCoverPullbackContinuousMulEquivOfConj C f u a ha (doubleCoverPullback C f).z =
      (doubleCoverPullback C f).z := by
  apply Subtype.ext
  apply Prod.ext
  · exact a.map_one
  · change u * C.z * u⁻¹ = C.z
    rw [← C.z_central u, mul_assoc, mul_inv_cancel, mul_one]

section Topological

variable [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace V]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup V]

omit [TopologicalSpace G] [IsTopologicalGroup H] [IsTopologicalGroup G]
  [IsTopologicalGroup V] in
/-- A section of the pullback gives a continuous lift of the factor map
to the ambient cover.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem exists_coverLift_of_doubleCoverPullback_section
    (s : H →* P) (hs : Continuous s)
    (hproj : (doubleCoverPullback C f).proj.comp s = MonoidHom.id H) :
    ∃ F : H →* V, Continuous F ∧ C.proj.comp F = f := by
  let t := doubleCoverPullbackToTotal C f
  refine ⟨t.comp s, (continuous_snd.comp continuous_subtype_val).comp hs, ?_⟩
  apply MonoidHom.ext
  intro x
  exact (DFunLike.congr_fun (doubleCoverPullback_commutes C f) (s x)).trans
    (congrArg f (DFunLike.congr_fun hproj x))

omit [TopologicalSpace G] [IsTopologicalGroup H] [IsTopologicalGroup G]
  [IsTopologicalGroup V] in
/-- An equivalence of the pullback with a prescribed double cover gives
a continuous lift from that cover preserving the distinguished element.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem exists_coverLift_of_doubleCoverPullback_equiv
    {W : Type*} [Group W] [TopologicalSpace W] (D : AlgebraicDoubleCover H W)
    (e : P ≃ₜ* W) (he : ∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x)
    (hz : e (doubleCoverPullback C f).z = D.z) :
    ∃ F : W →* V, Continuous F ∧ C.proj.comp F = f.comp D.proj ∧ F D.z = C.z := by
  let t := doubleCoverPullbackToTotal C f
  refine ⟨t.comp e.symm.toMonoidHom, (continuous_snd.comp continuous_subtype_val).comp
    e.symm.continuous, ?_, ?_⟩
  · apply MonoidHom.ext
    intro x
    change C.proj (t (e.symm x)) = f (D.proj x)
    rw [show C.proj (t (e.symm x)) = f ((doubleCoverPullback C f).proj (e.symm x)) from
      DFunLike.congr_fun (doubleCoverPullback_commutes C f) (e.symm x),
      ← he, e.apply_symm_apply]
  · change t (e.symm D.z) = C.z
    rw [← hz, e.symm_apply_apply]
    rfl

/-- The pullback along a continuous homomorphism is a topological
double cover for the inherited topology of the fibre product.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem isTopologicalDoubleCover_doubleCoverPullback
    (hC : IsTopologicalDoubleCover C) (hf : Continuous f) :
    IsTopologicalDoubleCover (doubleCoverPullback C f) := by
  let F := (MonoidHom.id H).prodMap C.proj
  have hF : IsLocalHomeomorph (F : H × V → H × G) := by
    apply IsLocalHomeomorph.mk
    intro x
    obtain ⟨e, he, hfe⟩ := hC.isLocalHomeomorph x.2
    exact ⟨(OpenPartialHomeomorph.refl H).prod e, ⟨Set.mem_univ _, he⟩,
      fun y _ ↦ Prod.ext rfl (congrFun hfe y.2)⟩
  have hFs : Function.Surjective F := fun x ↦ by
    obtain ⟨y, hy⟩ := C.surjective x.2
    exact ⟨(x.1, y), Prod.ext rfl hy⟩
  let graph : Set (H × G) := {x | f x.1 = x.2}
  let e : graph ≃ₜ H :=
    { toFun := fun x ↦ x.val.1
      invFun := fun x ↦ ⟨(x, f x), rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk hf).subtype_mk _ }
  have h := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph F hF hFs
  exact (h.restrictPreimage graph).homeomorph_comp e

end Topological

end Langlands.RealCoveringGroups
