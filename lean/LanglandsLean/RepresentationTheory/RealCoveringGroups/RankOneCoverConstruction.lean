import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedRankOneRotationPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Construction of the connected rank-one topological double cover

The actual Iwasawa homeomorphism belongs to
`unitary_shimura.sl2_iwasawa_coordinates`; the covering construction belongs
to `unitary_shimura.connected_rank_one_rotation_period`. Both nodes have primary
topic `RepresentationTheory.RealCoveringGroups`.

ABPTV uses the connected double cover of the real special linear group in
the integration discussion following (4.3), p. 710, and its source rotation
elements following (4.7), p. 711. The construction here supplies that
topological source. It does not assert integration of root homomorphisms
or a smooth covering structure.

The base remains Ma's original `RealSL 2`, with its original matrix
topology and group law. Real Iwasawa coordinates give a covering from
real three-space. Multiplication and inversion are constructed by lifting
the original matrix operations; every group law follows from uniqueness
of continuous covering lifts. The cyclic subgroup of four-pi rotations is
then quotiented using Mathlib's existing quotient group and quotient
topology. This yields Ma's existing `AlgebraicDoubleCover` structure.

Private general covering lemmas and auxiliary calculations are deliberately
unmarked. No universal-cover or double-cover existence is assumed. The
private `Multiplicative` wrapper is used solely to express the real additive
rotation parameter as the source of an ordinary multiplicative homomorphism.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Matrix
namespace Langlands.RealCoveringGroups

/-- The Iwasawa product is the original rotation, positive diagonal matrix, and upper unipotent matrix, in that order.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2IwasawaSynthesis (p : Circle × ℝ × ℝ) : RealCoveringGroup.RealSL 2 :=
  sl2CircleRotation p.1 * sl2Diagonal p.2.1 * sl2Unipotent p.2.2

private theorem synthesis_coe (p : Circle × ℝ × ℝ) :
    (sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(p.1 : ℂ).re * Real.exp p.2.1,
        (p.1 : ℂ).re * Real.exp p.2.1 * p.2.2 + (p.1 : ℂ).im * (Real.exp p.2.1)⁻¹;
        -(p.1 : ℂ).im * Real.exp p.2.1,
        -(p.1 : ℂ).im * Real.exp p.2.1 * p.2.2 + (p.1 : ℂ).re * (Real.exp p.2.1)⁻¹] := by
  simp only [sl2IwasawaSynthesis, sl2CircleRotation, sl2Diagonal, sl2Unipotent,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2_coe',
    Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]

private theorem synthesis_radius_sq (p : Circle × ℝ × ℝ) :
    (sl2IwasawaSynthesis p 0 0)^2 + (sl2IwasawaSynthesis p 1 0)^2 =
      (Real.exp p.2.1)^2 := by
  have hz := Circle.normSq_coe p.1
  rw [Complex.normSq_apply] at hz
  change ((sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) 0 0)^2 +
    ((sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) 1 0)^2 = _
  rw [synthesis_coe]
  dsimp
  nlinarith [sq_nonneg (Real.exp p.2.1)]

/-- The radius of the Iwasawa product is the exponential of its diagonal coordinate.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2IwasawaRadius_synthesis (p : Circle × ℝ × ℝ) :
    sl2IwasawaRadius (sl2IwasawaSynthesis p) = Real.exp p.2.1 := by
  rw [sl2IwasawaRadius, synthesis_radius_sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- The circle coordinate recovers the rotation factor of the Iwasawa product.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2IwasawaAngle_synthesis (p : Circle × ℝ × ℝ) :
    sl2IwasawaAngle (sl2IwasawaSynthesis p) = p.1 := by
  apply Circle.ext
  change ((sl2IwasawaSynthesis p 0 0 / sl2IwasawaRadius (sl2IwasawaSynthesis p) : ℝ) : ℂ) -
    Complex.I * ((sl2IwasawaSynthesis p 1 0 / sl2IwasawaRadius (sl2IwasawaSynthesis p) : ℝ) : ℂ) = _
  rw [sl2IwasawaRadius_synthesis]
  have he := synthesis_coe p
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) he
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) he
  dsimp at h00 h10
  rw [h00, h10]
  rw [mul_div_cancel_right₀ _ (Real.exp_ne_zero _), mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  apply Complex.ext <;> simp

/-- The logarithmic radius recovers the diagonal coordinate of the Iwasawa product.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2IwasawaLogRadius_synthesis (p : Circle × ℝ × ℝ) :
    sl2IwasawaLogRadius (sl2IwasawaSynthesis p) = p.2.1 := by
  simp [sl2IwasawaLogRadius, sl2IwasawaRadius_synthesis]

/-- The unipotent coordinate recovers the last coordinate of the Iwasawa product.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
theorem sl2IwasawaUnipotentParameter_synthesis (p : Circle × ℝ × ℝ) :
    sl2IwasawaUnipotentParameter (sl2IwasawaSynthesis p) = p.2.2 := by
  unfold sl2IwasawaUnipotentParameter
  rw [synthesis_radius_sq]
  apply (div_eq_iff (pow_ne_zero _ (Real.exp_ne_zero _))).mpr
  have hz := Circle.normSq_coe p.1
  rw [Complex.normSq_apply] at hz
  change ((sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
      ((sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) 0 1) +
      ((sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) 1 0) *
      ((sl2IwasawaSynthesis p : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = _
  rw [synthesis_coe]
  dsimp
  linear_combination (Real.exp p.2.1)^2 * p.2.2 * hz

/-- The actual special linear group is homeomorphic to the circle times two real lines by its existing Iwasawa coordinates.

Blueprint: unitary_shimura.sl2_iwasawa_coordinates
-/
def sl2IwasawaHomeomorph : RealCoveringGroup.RealSL 2 ≃ₜ Circle × ℝ × ℝ where
  toFun g := (sl2IwasawaAngle g, sl2IwasawaLogRadius g, sl2IwasawaUnipotentParameter g)
  invFun := sl2IwasawaSynthesis
  left_inv g := (sl2_iwasawa_decomposition g).symm
  right_inv p := by simp [sl2IwasawaAngle_synthesis, sl2IwasawaLogRadius_synthesis,
    sl2IwasawaUnipotentParameter_synthesis]
  continuous_toFun := continuous_sl2IwasawaAngle.prodMk
    (continuous_sl2IwasawaLogRadius.prodMk continuous_sl2IwasawaUnipotentParameter)
  continuous_invFun := by
    exact ((continuous_sl2CircleRotation.comp continuous_fst).mul
      (continuous_sl2Diagonal.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_sl2Unipotent.comp (continuous_snd.comp continuous_snd))


open Topology

private theorem covering_prodMap_id {E X Y : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map f (id : Y → Y)) := by
  intro p
  suffices h : IsEvenlyCovered (Prod.map f (id : Y → Y)) p ↥(f ⁻¹' {p.1}) from
    h.to_isEvenlyCovered_preimage
  obtain ⟨hI,U,hpU,hU,hfU,H,hH⟩ := hf p.1
  let := hI
  refine ⟨hI, U ×ˢ Set.univ, ⟨hpU, Set.mem_univ _⟩,
    hU.prod isOpen_univ, ?_, ?_⟩
  · convert hfU.preimage (continuous_fst : Continuous (Prod.fst : E × Y → E)) using 1
    ext u
    simp
  let e : (Prod.map f (id : Y → Y)) ⁻¹' (U ×ˢ Set.univ) ≃ₜ
      (U ×ˢ Set.univ) × (f ⁻¹' {p.1}) :=
    { toFun := fun u ↦ (⟨(f u.1.1, u.1.2),u.2⟩, (H ⟨u.1.1,u.2.1⟩).2)
      invFun := fun v ↦ ⟨((H.symm (⟨v.1.1.1,v.1.2.1⟩,v.2)).1,v.1.1.2),
        (H.symm (⟨v.1.1.1,v.1.2.1⟩,v.2)).2, Set.mem_univ _⟩
      left_inv := by
        intro u
        apply Subtype.ext
        apply Prod.ext
        · have he : (⟨f u.1.1,u.2.1⟩, (H ⟨u.1.1,u.2.1⟩).2) = H ⟨u.1.1,u.2.1⟩ := by
            apply Prod.ext
            · apply Subtype.ext
              exact (hH ⟨u.1.1,u.2.1⟩).symm
            · rfl
          simp only [he, H.symm_apply_apply]
        · rfl
      right_inv := by
        intro v
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · have he := hH (H.symm (⟨v.1.1.1,v.1.2.1⟩,v.2))
            simpa using he.symm
          · rfl
        · change (H (H.symm (⟨v.1.1.1,v.1.2.1⟩,v.2))).2 = v.2
          exact congrArg Prod.snd (H.apply_symm_apply (⟨v.1.1.1,v.1.2.1⟩,v.2))
      continuous_toFun := by
        apply Continuous.prodMk
        · apply Continuous.subtype_mk
          exact (hf.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val)
        · exact continuous_snd.comp (H.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.prodMk
        · exact continuous_subtype_val.comp (H.symm.continuous.comp
            (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              continuous_snd))
        · exact continuous_snd.comp (continuous_subtype_val.comp continuous_fst) }
  exact ⟨e, fun u ↦ rfl⟩

private instance simplyConnectedProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance, ?_⟩
  rintro ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
  refine ⟨fun a b ↦ ?_⟩
  rw [← Path.Homotopic.prod_projLeft_projRight a,
    ← Path.Homotopic.prod_projLeft_projRight b]
  congr 1 <;> exact Subsingleton.elim _ _
variable {U G : Type*} [TopologicalSpace U] [SimplyConnectedSpace U]
  [LocallyPathConnectedSpace U] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  (p : U → G) (hp : IsCoveringMap p) (e : U) (he : p e = 1)

private def coverMul : C(U × U, U) :=
  (hp.existsUnique_continuousMap_lifts
    ⟨fun x : U × U ↦ p x.1 * p x.2,
      (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd)⟩
    (e,e) e (by simp [he])).choose

private theorem coverMul_e : coverMul p hp e he (e,e) = e :=
  (hp.existsUnique_continuousMap_lifts
    ⟨fun x : U × U ↦ p x.1 * p x.2,
      (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd)⟩
    (e,e) e (by simp [he])).choose_spec.1.1

private theorem coverMul_proj (u v : U) :
    p (coverMul p hp e he (u,v)) = p u * p v :=
  congrFun (hp.existsUnique_continuousMap_lifts
    ⟨fun x : U × U ↦ p x.1 * p x.2,
      (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd)⟩
    (e,e) e (by simp [he])).choose_spec.1.2 (u,v)

private def coverInv : C(U,U) :=
  (hp.existsUnique_continuousMap_lifts ⟨fun u ↦ (p u)⁻¹,hp.continuous.inv⟩
    e e (by simp [he])).choose

private theorem coverInv_e : coverInv p hp e he e = e :=
  (hp.existsUnique_continuousMap_lifts ⟨fun u ↦ (p u)⁻¹,hp.continuous.inv⟩
    e e (by simp [he])).choose_spec.1.1

private theorem coverInv_proj (u : U) : p (coverInv p hp e he u) = (p u)⁻¹ :=
  congrFun (hp.existsUnique_continuousMap_lifts ⟨fun u ↦ (p u)⁻¹,hp.continuous.inv⟩
    e e (by simp [he])).choose_spec.1.2 u

private theorem coverMul_one (u : U) : coverMul p hp e he (u,e) = u := by
  have h := hp.eq_of_comp_eq
    ((coverMul p hp e he).continuous.comp (continuous_id.prodMk continuous_const))
    continuous_id (a := e) (by ext u; simp [coverMul_proj,he]) (coverMul_e p hp e he)
  exact congrFun h u

private theorem one_coverMul (u : U) : coverMul p hp e he (e,u) = u := by
  have h := hp.eq_of_comp_eq
    ((coverMul p hp e he).continuous.comp (continuous_const.prodMk continuous_id))
    continuous_id (a := e) (by ext u; simp [coverMul_proj,he]) (coverMul_e p hp e he)
  exact congrFun h u

private theorem coverMul_assoc (u v w : U) :
    coverMul p hp e he (coverMul p hp e he (u,v),w) =
      coverMul p hp e he (u,coverMul p hp e he (v,w)) := by
  have h := hp.eq_of_comp_eq (g₁ := fun x : U × U × U ↦
      coverMul p hp e he (coverMul p hp e he (x.1,x.2.1),x.2.2))
    (g₂ := fun x : U × U × U ↦
      coverMul p hp e he (x.1,coverMul p hp e he x.2))
    (by fun_prop) (by fun_prop) (a := (e,e,e))
    (by ext x; simp only [Function.comp_apply, coverMul_proj, mul_assoc])
    (by simp only [coverMul_e])
  exact congrFun h (u,v,w)

private theorem coverInv_coverMul (u : U) :
    coverMul p hp e he (coverInv p hp e he u,u) = e := by
  have h := hp.eq_of_comp_eq (g₁ := fun x : U ↦
      coverMul p hp e he (coverInv p hp e he x,x))
    (g₂ := fun _ : U ↦ e)
    (by fun_prop) continuous_const (a := e)
    (by ext x; simp only [Function.comp_apply, coverMul_proj, coverInv_proj, inv_mul_cancel,he])
    (by simp only [coverInv_e,coverMul_e])
  exact congrFun h u

@[instance_reducible] private def simplyConnectedCoveringGroup : Group U where
  mul u v := coverMul p hp e he (u,v)
  one := e
  inv := coverInv p hp e he
  mul_assoc := coverMul_assoc p hp e he
  one_mul := one_coverMul p hp e he
  mul_one := coverMul_one p hp e he
  inv_mul_cancel := coverInv_coverMul p hp e he

private def simplyConnectedCoveringProjection :
    letI := simplyConnectedCoveringGroup p hp e he
    U →* G :=
  letI := simplyConnectedCoveringGroup p hp e he
  { toFun := p
    map_one' := he
    map_mul' := coverMul_proj p hp e he }

private theorem simplyConnectedCoveringGroup_isTopologicalGroup :
    letI := simplyConnectedCoveringGroup p hp e he
    IsTopologicalGroup U := by
  let := simplyConnectedCoveringGroup p hp e he
  exact {
    continuous_mul := (coverMul p hp e he).continuous
    continuous_inv := (coverInv p hp e he).continuous }

section Universal

/-- The space of lifted Iwasawa coordinates consists of triples of real numbers. The group law constructed below is the lift of matrix multiplication, not coordinatewise multiplication.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def Sl2UniversalCover := ℝ × ℝ × ℝ

instance sl2UniversalCoverTopology : TopologicalSpace Sl2UniversalCover := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))
instance sl2UniversalCoverContractible : ContractibleSpace Sl2UniversalCover := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ))
instance sl2UniversalCoverLocallyPathConnected : LocallyPathConnectedSpace Sl2UniversalCover :=
  inferInstanceAs (LocallyPathConnectedSpace (ℝ × ℝ × ℝ))

/-- The lifted Iwasawa coordinate space has its original real product topology.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2UniversalCoverCoordinates : Sl2UniversalCover ≃ₜ ℝ × ℝ × ℝ := Homeomorph.refl _

/-- The covering projection sends the lifted coordinates `(t,s,x)` to the original matrix product `R(t) A(s) N(x)`.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2UniversalProjection (u : Sl2UniversalCover) : RealCoveringGroup.RealSL 2 :=
  sl2IwasawaSynthesis (Circle.exp u.1,u.2)

/-- The lifted Iwasawa projection is a covering map, by the real exponential covering of the circle and the actual Iwasawa homeomorphism.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalProjection_isCoveringMap : IsCoveringMap sl2UniversalProjection :=
  (covering_prodMap_id (Y := ℝ × ℝ) Circle.isCoveringMap_exp).homeomorph_comp
    sl2IwasawaHomeomorph.symm

/-- Every original special linear matrix has a lift to real Iwasawa coordinates.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalProjection_surjective : Function.Surjective sl2UniversalProjection := by
  intro g
  obtain ⟨t, ht⟩ := Circle.exp_surjective (sl2IwasawaAngle g)
  refine ⟨(t,sl2IwasawaLogRadius g,sl2IwasawaUnipotentParameter g), ?_⟩
  change sl2IwasawaSynthesis (Circle.exp t,_,_) = g
  rw [ht]
  exact (sl2_iwasawa_decomposition g).symm

private theorem projection_zero : sl2UniversalProjection (0,0,0) = 1 := by
  simp [sl2UniversalProjection,sl2IwasawaSynthesis]

instance sl2UniversalCoverGroup : Group Sl2UniversalCover :=
  simplyConnectedCoveringGroup sl2UniversalProjection sl2UniversalProjection_isCoveringMap
    (0,0,0) projection_zero

instance sl2UniversalCoverTopologicalGroup : IsTopologicalGroup Sl2UniversalCover :=
  simplyConnectedCoveringGroup_isTopologicalGroup sl2UniversalProjection
    sl2UniversalProjection_isCoveringMap (0,0,0) projection_zero

/-- The lifted Iwasawa projection is a group homomorphism for the group law constructed by covering lifts.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2UniversalCoverProjection : Sl2UniversalCover →* RealCoveringGroup.RealSL 2 :=
  simplyConnectedCoveringProjection sl2UniversalProjection sl2UniversalProjection_isCoveringMap
    (0,0,0) projection_zero

/-- The identity of the constructed covering group has all three coordinates zero.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalCover_one : (1 : Sl2UniversalCover) = (0,0,0) := rfl

/-- The covering homomorphism is the original Iwasawa projection.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalCoverProjection_apply (u : Sl2UniversalCover) :
    sl2UniversalCoverProjection u = sl2IwasawaSynthesis (Circle.exp u.1,u.2) := rfl

/-- The kernel of the constructed universal covering homomorphism is central, by uniqueness of continuous covering lifts.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalCoverProjection_ker_le_center :
    sl2UniversalCoverProjection.ker ≤ Subgroup.center Sl2UniversalCover := by
  intro u hu
  apply Subgroup.mem_center_iff.mpr
  intro v
  have hh := sl2UniversalProjection_isCoveringMap.eq_of_comp_eq
    (g₁ := fun v : Sl2UniversalCover ↦ v * u) (g₂ := fun v : Sl2UniversalCover ↦ u * v)
    (continuous_id.mul continuous_const) (continuous_const.mul continuous_id) (a := 1)
    (by
      funext v
      change sl2UniversalCoverProjection (v*u) = sl2UniversalCoverProjection (u*v)
      have hu' : sl2UniversalCoverProjection u = 1 := hu
      rw [map_mul,map_mul,hu',mul_one,one_mul])
    ((one_mul u).trans (mul_one u).symm)
  exact congrFun hh v

/-- The lifted rotation is the triple `(t,0,0)` in the constructed covering group.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2UniversalRotation (t : ℝ) : Sl2UniversalCover := (t,0,0)

/-- The lifted rotation is continuous in the original real coordinate topology.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem continuous_sl2UniversalRotation : Continuous sl2UniversalRotation :=
  continuous_id.prodMk (continuous_const.prodMk continuous_const)

/-- The lifted rotation starts at the identity of the covering group.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
@[simp] theorem sl2UniversalRotation_zero : sl2UniversalRotation 0 = 1 := rfl

/-- The lifted rotation projects to the literal special linear matrix rotation.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
@[simp] theorem sl2UniversalRotation_proj (t : ℝ) :
    sl2UniversalCoverProjection (sl2UniversalRotation t) = sl2Rotation t := by
  change sl2CircleRotation (Circle.exp t) * sl2Diagonal 0 * sl2Unipotent 0 = _
  rw [sl2Diagonal_zero,sl2Unipotent_zero,mul_one,mul_one,sl2CircleRotation_exp]

/-- The lifted rotation carries real addition to the constructed group multiplication.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalRotation_add (s t : ℝ) :
    sl2UniversalRotation (s+t) = sl2UniversalRotation s * sl2UniversalRotation t := by
  have hh := sl2UniversalProjection_isCoveringMap.eq_of_comp_eq
    (g₁ := fun x : ℝ × ℝ ↦ sl2UniversalRotation (x.1+x.2))
    (g₂ := fun x : ℝ × ℝ ↦ sl2UniversalRotation x.1 * sl2UniversalRotation x.2)
    (continuous_sl2UniversalRotation.comp (continuous_fst.add continuous_snd))
    ((continuous_sl2UniversalRotation.comp continuous_fst).mul
      (continuous_sl2UniversalRotation.comp continuous_snd)) (a := (0,0))
    (by
      funext x
      change sl2UniversalCoverProjection (sl2UniversalRotation (x.1+x.2)) =
        sl2UniversalCoverProjection (sl2UniversalRotation x.1 * sl2UniversalRotation x.2)
      rw [map_mul,sl2UniversalRotation_proj,sl2UniversalRotation_proj,
        sl2UniversalRotation_proj,sl2Rotation_add])
    (by rw [zero_add,sl2UniversalRotation_zero,mul_one])
  exact congrFun hh (s,t)

private def universalRotationHom : Multiplicative ℝ →* Sl2UniversalCover where
  toFun t := sl2UniversalRotation t.toAdd
  map_one' := sl2UniversalRotation_zero
  map_mul' := sl2UniversalRotation_add

/-- Integer powers of the lifted rotation multiply its real parameter by that integer.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalRotation_zpow (t : ℝ) (n : ℤ) :
    sl2UniversalRotation t ^ n = sl2UniversalRotation (n*t) := by
  have h := (universalRotationHom.map_zpow (Multiplicative.ofAdd t) n).symm
  change sl2UniversalRotation t ^ n = sl2UniversalRotation (n • t) at h
  simpa only [zsmul_eq_mul] using h

/-- The kernel of the universal covering homomorphism consists exactly of rotations by integral multiples of two pi.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2UniversalCoverProjection_kernel_iff (u : Sl2UniversalCover) :
    sl2UniversalCoverProjection u = 1 ↔ ∃ n : ℤ, u = sl2UniversalRotation (n*(2*Real.pi)) := by
  constructor
  · intro hu
    have h := congrArg sl2IwasawaHomeomorph hu
    change (sl2IwasawaAngle (sl2IwasawaSynthesis (Circle.exp u.1,u.2)),
        sl2IwasawaLogRadius (sl2IwasawaSynthesis (Circle.exp u.1,u.2)),
        sl2IwasawaUnipotentParameter (sl2IwasawaSynthesis (Circle.exp u.1,u.2))) =
      (sl2IwasawaAngle 1,sl2IwasawaLogRadius 1,sl2IwasawaUnipotentParameter 1) at h
    simp only [sl2IwasawaAngle_synthesis, sl2IwasawaLogRadius_synthesis,
      sl2IwasawaUnipotentParameter_synthesis,sl2IwasawaAngle_one,
      sl2IwasawaLogRadius_one,sl2IwasawaUnipotentParameter_one,Prod.mk.injEq] at h
    obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp h.1
    exact ⟨n,Prod.ext hn (Prod.ext h.2.1 h.2.2)⟩
  · rintro ⟨n,rfl⟩
    change sl2IwasawaSynthesis (Circle.exp (n*(2*Real.pi)),0,0) = 1
    rw [Circle.exp_eq_one.mpr ⟨n,rfl⟩]
    simp [sl2IwasawaSynthesis]

end Universal

section Double

/-- The subgroup used for the double cover is the existing cyclic subgroup generated by the lifted rotation through four pi.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2FourPiSubgroup : Subgroup Sl2UniversalCover :=
  Subgroup.zpowers (sl2UniversalRotation (4*Real.pi))

/-- Every four-pi integral rotation projects to the identity matrix.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2FourPiSubgroup_le_kernel : sl2FourPiSubgroup ≤ sl2UniversalCoverProjection.ker := by
  apply Subgroup.zpowers_le.mpr
  change sl2UniversalCoverProjection (sl2UniversalRotation (4*Real.pi)) = 1
  apply (sl2UniversalCoverProjection_kernel_iff _).mpr
  refine ⟨2,?_⟩
  congr 1
  norm_num
  ring

instance sl2FourPiSubgroupNormal : sl2FourPiSubgroup.Normal where
  conj_mem n hn g := by
    have hc := sl2UniversalCoverProjection_ker_le_center (sl2FourPiSubgroup_le_kernel hn)
    have hcomm := (Subgroup.mem_center_iff.mp hc) g
    rw [hcomm,mul_assoc,mul_inv_cancel,mul_one]
    exact hn

instance sl2UniversalCoverT2 : T2Space Sl2UniversalCover :=
  inferInstanceAs (T2Space (ℝ × ℝ × ℝ))

instance sl2FourPiSubgroupDiscrete : DiscreteTopology sl2FourPiSubgroup := by
  have hk : DiscreteTopology sl2UniversalCoverProjection.ker :=
    (sl2UniversalProjection_isCoveringMap 1).discreteTopology_fiber
  exact DiscreteTopology.of_subset hk sl2FourPiSubgroup_le_kernel

/-- The double-cover projection is the existing quotient-group lift of the universal covering homomorphism through the four-pi subgroup.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2DoubleCoverProjection :
    Sl2UniversalCover ⧸ sl2FourPiSubgroup →* RealCoveringGroup.RealSL 2 :=
  QuotientGroup.lift sl2FourPiSubgroup sl2UniversalCoverProjection sl2FourPiSubgroup_le_kernel

/-- The distinguished element of the double-cover kernel is the quotient class of the lifted rotation through two pi.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2DoubleCoverKernelElement : Sl2UniversalCover ⧸ sl2FourPiSubgroup :=
  QuotientGroup.mk (sl2UniversalRotation (2*Real.pi))

/-- The distinguished kernel element has square one, because its square is the class of the four-pi generator.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCoverKernelElement_sq : sl2DoubleCoverKernelElement^2 = 1 := by
  change (QuotientGroup.mk' sl2FourPiSubgroup (sl2UniversalRotation (2*Real.pi)))^2 = 1
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  have he : sl2UniversalRotation (2*Real.pi)^2 = sl2UniversalRotation (4*Real.pi) := by
    rw [pow_two,← sl2UniversalRotation_add]
    congr 1
    ring
  rw [he]
  exact Subgroup.mem_zpowers _

/-- The two-pi class is nonidentity: two pi is not an integral multiple of four pi.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCoverKernelElement_ne_one : sl2DoubleCoverKernelElement ≠ 1 := by
  intro h
  have hm := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨n,hn⟩ := hm
  change sl2UniversalRotation (4*Real.pi)^n = sl2UniversalRotation (2*Real.pi) at hn
  rw [sl2UniversalRotation_zpow] at hn
  have hn' : (n:ℝ)*(4*Real.pi) = 2*Real.pi := congrArg (fun u : Sl2UniversalCover ↦ u.1) hn
  have he : (n:ℝ)*2 = 1 := by nlinarith [Real.pi_pos]
  have hi : n*2 = 1 := by exact_mod_cast he
  omega

/-- The two-pi class is central in the quotient covering group.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCoverKernelElement_central
    (x : Sl2UniversalCover ⧸ sl2FourPiSubgroup) :
    sl2DoubleCoverKernelElement * x = x * sl2DoubleCoverKernelElement := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    change QuotientGroup.mk (sl2UniversalRotation (2*Real.pi)) * QuotientGroup.mk u =
      QuotientGroup.mk u * QuotientGroup.mk (sl2UniversalRotation (2*Real.pi))
    rw [← QuotientGroup.mk_mul,← QuotientGroup.mk_mul]
    congr 1
    apply Eq.symm
    apply (Subgroup.mem_center_iff.mp (sl2UniversalCoverProjection_ker_le_center ?_)) u
    change sl2UniversalCoverProjection (sl2UniversalRotation (2*Real.pi)) = 1
    apply (sl2UniversalCoverProjection_kernel_iff _).mpr
    exact ⟨1,by simp⟩

private theorem double_kernel_zpow (n : ℤ) :
    sl2DoubleCoverKernelElement ^ n = 1 ∨
      sl2DoubleCoverKernelElement ^ n = sl2DoubleCoverKernelElement := by
  have horder : orderOf sl2DoubleCoverKernelElement = 2 :=
    orderOf_eq_prime sl2DoubleCoverKernelElement_sq sl2DoubleCoverKernelElement_ne_one
  rw [← zpow_mod_orderOf, horder]
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn <;> simp [hn]

/-- The kernel of the quotient projection consists exactly of the identity and the distinguished two-pi class.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCoverProjection_kernel_iff
    (x : Sl2UniversalCover ⧸ sl2FourPiSubgroup) :
    sl2DoubleCoverProjection x = 1 ↔ x = 1 ∨ x = sl2DoubleCoverKernelElement := by
  constructor
  · induction x using QuotientGroup.induction_on with
    | H u =>
      intro hu
      change sl2UniversalCoverProjection u = 1 at hu
      obtain ⟨n,hn⟩ := (sl2UniversalCoverProjection_kernel_iff u).mp hu
      rw [hn]
      have hq : (QuotientGroup.mk (sl2UniversalRotation (n*(2*Real.pi))) :
          Sl2UniversalCover ⧸ sl2FourPiSubgroup) = sl2DoubleCoverKernelElement ^ n := by
        rw [← sl2UniversalRotation_zpow]
        exact (QuotientGroup.mk' sl2FourPiSubgroup).map_zpow _ _
      rw [hq]
      exact double_kernel_zpow n
  · rintro (rfl | rfl)
    · exact map_one _
    · change sl2UniversalCoverProjection (sl2UniversalRotation (2*Real.pi)) = 1
      apply (sl2UniversalCoverProjection_kernel_iff _).mpr
      exact ⟨1,by simp⟩

/-- The quotient covering projection is surjective onto the original matrix special linear group.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCoverProjection_surjective : Function.Surjective sl2DoubleCoverProjection := by
  intro g
  obtain ⟨u,hu⟩ := sl2UniversalProjection_surjective g
  exact ⟨QuotientGroup.mk u,hu⟩

/-- The constructed quotient group, projection, and two-pi class form Ma's existing algebraic central double cover of the actual special linear group.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
def sl2DoubleCover : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2)
    (Sl2UniversalCover ⧸ sl2FourPiSubgroup) where
  proj := sl2DoubleCoverProjection
  z := sl2DoubleCoverKernelElement
  z_ne_one := sl2DoubleCoverKernelElement_ne_one
  z_mul_z := by simpa only [pow_two] using sl2DoubleCoverKernelElement_sq
  z_central := sl2DoubleCoverKernelElement_central
  surjective := sl2DoubleCoverProjection_surjective
  kernel_iff := sl2DoubleCoverProjection_kernel_iff

/-- The actual quotient projection is a topological covering map, by its quotient topology and discrete two-element kernel.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCover_isCoveringMap :
    IsCoveringMap (sl2DoubleCover.proj :
      Sl2UniversalCover ⧸ sl2FourPiSubgroup → RealCoveringGroup.RealSL 2) := by
  have hq : IsQuotientMap (sl2DoubleCoverProjection :
      Sl2UniversalCover ⧸ sl2FourPiSubgroup → RealCoveringGroup.RealSL 2) :=
    isQuotientMap_quotient_mk'.of_comp_isQuotientMap
      (sl2UniversalProjection_isCoveringMap.isQuotientMap sl2UniversalProjection_surjective)
  have : Finite sl2DoubleCoverProjection.ker := proj_ker_finite sl2DoubleCover
  have hd : IsDiscrete (sl2DoubleCoverProjection.ker : Set (Sl2UniversalCover ⧸ sl2FourPiSubgroup)) :=
    (Set.toFinite _).isDiscrete
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd).isCoveringMap

/-- The constructed double-cover group is connected, as a continuous image of real three-space.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCover_connected : ConnectedSpace (Sl2UniversalCover ⧸ sl2FourPiSubgroup) :=
  (QuotientGroup.mk_surjective : Function.Surjective
    (QuotientGroup.mk : Sl2UniversalCover → Sl2UniversalCover ⧸ sl2FourPiSubgroup)).connectedSpace
    continuous_quotient_mk'

instance sl2DoubleCoverConnectedSpace :
    ConnectedSpace (Sl2UniversalCover ⧸ sl2FourPiSubgroup) := sl2DoubleCover_connected

/-- In the constructed connected double cover, the identity-based rotation lift at two pi is the distinguished nonidentity kernel element.

Blueprint: unitary_shimura.connected_rank_one_rotation_period
-/
theorem sl2DoubleCover_rotation_two_pi :
    sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap (2*Real.pi) =
      sl2DoubleCoverKernelElement :=
  sl2RotationLift_two_pi_eq_z sl2DoubleCover sl2DoubleCover_isCoveringMap

end Double
end Langlands.RealCoveringGroups
