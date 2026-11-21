import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.AlgebraicGeometry.FixedSubgroupSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compactness of the original Cartan fixed subgroup

The original real-point group retains its regular-function topology. A closed
immersion into a general linear group that realizes the given automorphism
as inverse transpose makes the original fixed subgroup compact. This proves
the compactness implication in Comparison A1.3. The existence of the faithful
Cartan realization and the real-point Lie structures are separate assertions.

## Knowledge base

The home entry is `unitary_shimura.cartan_fixed_lie_structure`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Topology
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.RealCoveringGroups

open Langlands.AlgebraicGeometry

/-- The real orthogonal matrices on a finite coordinate set form a compact set.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem isCompact_orthogonalGroup_matrix (I : Type*) [Fintype I] [DecidableEq I] :
    IsCompact (Matrix.orthogonalGroup I ℝ : Set (Matrix I I ℝ)) := by
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  refine hbox.matrix.of_isClosed_subset ?_ ?_
  · have heq : (Matrix.orthogonalGroup I ℝ : Set (Matrix I I ℝ)) =
        {A | A * Aᵀ = 1} := Set.ext fun _ ↦ Matrix.mem_orthogonalGroup_iff I ℝ
    rw [heq]
    exact isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  · intro A hA i j
    have h := congrArg (fun M : Matrix I I ℝ ↦ M i i)
      ((Matrix.mem_orthogonalGroup_iff I ℝ).mp hA)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    have hle : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k ↦ A i k * A i k) (fun k _ ↦ mul_self_nonneg (A i k)) (Finset.mem_univ j)
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hle)

private theorem isCompact_orthogonal_units (n : ℕ) :
    IsCompact {g : Matrix.GeneralLinearGroup (Fin n) ℝ |
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ} := by
  let f (A : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    ⟨A, (A : Matrix (Fin n) (Fin n) ℝ)ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp A.property,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property⟩
  have hf : Continuous f :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩
  have h : Set.range f = {g : Matrix.GeneralLinearGroup (Fin n) ℝ |
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ} := by
    ext g
    constructor
    · rintro ⟨A, rfl⟩
      exact A.property
    · intro hg
      exact ⟨⟨g, hg⟩, Units.ext rfl⟩
  rw [← h]
  let : CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
    isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup_matrix (Fin n))
  exact isCompact_range hf

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
    [GrpObj (Scheme.asOver G (Spec (.of ℝ)))] (n : ℕ)

local instance cartanMatrixRealPointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

/-- In a faithful algebraic inverse-transpose realization of the original automorphism,
its fixed subgroup is compact in the inherited topology of the original real points. -/
theorem cartanFixedSubgroup_compactSpace_of_closedImmersion
    (f : Grp.mk (Scheme.asOver G (Spec (.of ℝ))) ⟶ TauCeti.GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] (θ : MulAut (points ℝ G ℝ))
    (hθ : ∀ g, (generalLinearRealPointHom G n f (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((generalLinearRealPointHom G n f g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    CompactSpace (cartanFixedSubgroup θ) := by
  let R := generalLinearRealPointHom G n f
  have hR := isClosedEmbedding_generalLinearRealPointHom G n f
  have hset : (cartanFixedSubgroup θ : Set (points ℝ G ℝ)) =
      R ⁻¹' {u | (u : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ} := by
    ext g
    change θ g = g ↔ (R g : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ
    rw [Matrix.mem_orthogonalGroup_iff]
    have he :
        (R g : Matrix (Fin n) (Fin n) ℝ)ᵀ =
          (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ) ↔ θ g = g := by
      constructor
      · intro hh
        apply hR.injective
        apply Units.ext
        rw [hθ, ← hh, Matrix.transpose_transpose]
      · intro hg
        have hh := hθ g
        rw [hg] at hh
        simpa only [Matrix.transpose_transpose] using congrArg Matrix.transpose hh
    rw [← he]
    have hi : (R g : Matrix (Fin n) (Fin n) ℝ) *
        (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      congrArg Units.val (mul_inv_cancel (R g))
    refine ⟨fun h ↦ by rw [h]; exact hi, fun h ↦ ?_⟩
    exact (R g).isUnit.mul_right_injective (h.trans hi.symm)
  apply (isCompact_iff_compactSpace (s := (cartanFixedSubgroup θ : Set (points ℝ G ℝ)))).mp
  rw [hset]
  exact hR.isProperMap.isCompact_preimage (isCompact_orthogonal_units n)

/-- The original fixed subgroup on real points is the real-point subgroup of
the smooth algebraic equalizer of the involution and the identity. -/
theorem smooth_equalizer_and_realPoints_eq_cartanFixedSubgroup
    (G : Grp (Over (Spec (.of ℝ)))) [IsAffine G.X.left] [Smooth G.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (specOver ℝ ℝ ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) :
    let P := equalizerSubobject ϑ (𝟙 G)
    Smooth (P : Grp (Over (Spec (.of ℝ)))).X.hom ∧
      subgroupSchemePoints G P (specOver ℝ ℝ) = cartanFixedSubgroup θ := by
  refine ⟨smooth_equalizerSubobject_of_involutive G ϑ hϑ, ?_⟩
  ext x
  rw [mem_subgroupSchemePoints_equalizer_iff, mem_cartanFixedSubgroup, hθ x]
  simp only [Grp.id_hom_hom, Category.comp_id]

section CompactRealForm

variable (G : Scheme) [G.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver G (Spec (.of ℝ)))]

private def complexEvaluation (z : points ℝ G ℂ) : Γ(G, ⊤) →+* ℂ :=
  (z.left.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

/-- The topology on the original complex points induced by all global regular functions. -/
@[instance_reducible]
def complexPointsTopology : TopologicalSpace (points ℝ G ℂ) :=
  TopologicalSpace.induced (fun z a ↦ complexEvaluation G z a) inferInstance

local instance cartanComplexPointsTopology : TopologicalSpace (points ℝ G ℂ) :=
  complexPointsTopology G
local instance cartanRealFormPointsTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G

private theorem complexEvaluation_injective [IsAffine G] :
    Function.Injective (complexEvaluation G) := by
  intro z w h
  apply Over.OverMorphism.ext
  apply AlgebraicGeometry.ext_of_isAffine (Y := G)
  ext a
  apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
  exact DFunLike.congr_fun h a

section ClosedImmersion

variable {H : Scheme} [H.Over (Spec (.of ℝ))]
  [GrpObj (Scheme.asOver H (Spec (.of ℝ)))]

local instance cartanClosedImmersionComplexPointsTopology :
    TopologicalSpace (points ℝ H ℂ) := complexPointsTopology H

private theorem complexEvaluation_postcomp
    (i : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    (z : points ℝ H ℂ) (a : Γ(G, ⊤)) :
    complexEvaluation G (z ≫ i) a = complexEvaluation H z (i.left.appTop a) := by
  change (((z.left ≫ i.left).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) a) = _
  rw [Scheme.Hom.comp_appTop]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A closed immersion into an affine real algebraic group induces a closed
embedding on complex points in the regular-function topology.

Blueprint: unitary_shimura.cartan_fixed_lie_structure
-/
theorem isClosedEmbedding_complexPoints_closedImmersion [IsAffine G]
    (i : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    [IsClosedImmersion i.left] : IsClosedEmbedding (fun z : points ℝ H ℂ ↦ z ≫ i) := by
  obtain ⟨hH, hi⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine
    (X := H) (Y := G) i.left
  let : IsAffine H := hH
  let j := fun z : points ℝ H ℂ ↦ z ≫ i
  have hG : Continuous (fun z : points ℝ G ℂ ↦ fun a ↦ complexEvaluation G z a) :=
    continuous_induced_dom
  have hH' : Continuous (fun z : points ℝ H ℂ ↦ fun a ↦ complexEvaluation H z a) :=
    continuous_induced_dom
  have hj : Continuous j := by
    change @Continuous _ _ _ (TopologicalSpace.induced
      (fun z a ↦ complexEvaluation G z a) inferInstance) j
    rw [continuous_induced_rng, continuous_pi_iff]
    intro a
    simpa only [j, Function.comp_def, complexEvaluation_postcomp] using
      (continuous_apply (i.left.appTop a)).comp hH'
  let v : points ℝ G ℂ → (Γ(H, ⊤) → ℂ) :=
    fun z a ↦ complexEvaluation G z (Function.surjInv hi a)
  have hv : Continuous v := continuous_pi fun a ↦
    (continuous_apply (Function.surjInv hi a)).comp hG
  have hvj : v ∘ j = fun z a ↦ complexEvaluation H z a := by
    funext z a
    exact (complexEvaluation_postcomp G i z _).trans
      (congrArg (complexEvaluation H z) (Function.rightInverse_surjInv hi a))
  have hinj : Function.Injective (fun z : points ℝ H ℂ ↦ fun a ↦ complexEvaluation H z a) :=
    fun _ _ h ↦ complexEvaluation_injective H (RingHom.ext (congrFun h))
  refine ⟨IsEmbedding.of_comp hj hv (by
    rw [hvj]
    exact hinj.isEmbedding_induced), ?_⟩
  have hImage : Set.range j =
      ⋂ a : Γ(G, ⊤), ⋂ (_ : i.left.appTop a = 0), {z | complexEvaluation G z a = 0} := by
    ext z
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl⟩ a ha
      change complexEvaluation G (q ≫ i) a = 0
      rw [complexEvaluation_postcomp, ha, map_zero]
    · intro hz
      have hker : RingHom.ker i.left.appTop.hom ≤ RingHom.ker z.left.appTop.hom := by
        intro a ha
        change z.left.appTop a = 0
        apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
        change complexEvaluation G z a = (Scheme.ΓSpecIso (.of ℂ)).hom 0
        rw [show (Scheme.ΓSpecIso (.of ℂ)).hom 0 = 0 from
          map_zero (Scheme.ΓSpecIso (.of ℂ)).hom.hom]
        exact hz a ha
      obtain ⟨q, hq⟩ := affine_factor_of_ker_le (H := H) (G := G) i.left hi z.left hker
      let q' : points ℝ H ℂ := Over.homMk q (by
        change q ≫ (H.asOver (Spec (.of ℝ))).hom = (specOver ℝ ℂ).hom
        rw [← i.w, ← Category.assoc, hq]
        exact z.w)
      refine ⟨q', ?_⟩
      apply Over.OverMorphism.ext
      exact hq
  rw [hImage]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply a).comp hG) continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- The real form of a restricted involution is compact if the original
real form is compact and the inclusion is a closed immersion.

Blueprint: unitary_shimura.cartan_fixed_lie_structure
-/
theorem isCompact_realForm_of_closedImmersion [IsAffine G]
    (i : H.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    [IsClosedImmersion i.left]
    (f : G.asOver (Spec (.of ℝ)) ⟶ G.asOver (Spec (.of ℝ)))
    (g : H.asOver (Spec (.of ℝ)) ⟶ H.asOver (Spec (.of ℝ)))
    (hgi : g ≫ i = i ≫ f)
    (hcompact : IsCompact {z : points ℝ G ℂ | z ≫ f = points.map ℝ G Complex.conjAe.toAlgHom z}) :
    IsCompact {z : points ℝ H ℂ | z ≫ g = points.map ℝ H Complex.conjAe.toAlgHom z} := by
  let j := fun z : points ℝ H ℂ ↦ z ≫ i
  have hj : IsClosedEmbedding j := isClosedEmbedding_complexPoints_closedImmersion G i
  have heq : {z : points ℝ H ℂ | z ≫ g = points.map ℝ H Complex.conjAe.toAlgHom z} =
      j ⁻¹' {z : points ℝ G ℂ | z ≫ f = points.map ℝ G Complex.conjAe.toAlgHom z} := by
    ext z
    change (z ≫ g = points.map ℝ H Complex.conjAe.toAlgHom z) ↔
      j z ≫ f = points.map ℝ G Complex.conjAe.toAlgHom (j z)
    have h := hj.injective.eq_iff (a := z ≫ g)
      (b := points.map ℝ H Complex.conjAe.toAlgHom z)
    simpa only [j, points.map, Category.assoc, hgi] using h.symm
  rw [heq]
  exact hj.isCompact_preimage hcompact

end ClosedImmersion

private theorem complexEvaluation_ofReal (x : points ℝ G ℝ) (a : Γ(G, ⊤)) :
    complexEvaluation G (points.map ℝ G (Algebra.ofId ℝ ℂ) x) a =
      (realPointsEvaluation G x a : ℂ) := by
  let i : CommRingCat.of ℝ ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (algebraMap ℝ ℂ)
  let x' : Spec (.of ℝ) ⟶ G := x.left
  change ((Spec.map i ≫ x').appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) a =
    (x'.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom ≫ i) a
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]

private theorem complexEvaluation_conj (z : points ℝ G ℂ) (a : Γ(G, ⊤)) :
    complexEvaluation G (points.map ℝ G Complex.conjAe.toAlgHom z) a =
      Complex.conjAe (complexEvaluation G z a) := by
  let c : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom Complex.conjAe.toAlgHom.toRingHom
  let z' : Spec (.of ℂ) ⟶ G := z.left
  change ((Spec.map c ≫ z').appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) a =
    (z'.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom ≫ c) a
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]

private theorem exists_realPoint_of_im_zero [IsAffine G] (z : points ℝ G ℂ)
    (hz : ∀ a, (complexEvaluation G z a).im = 0) :
    ∃ x : points ℝ G ℝ, points.map ℝ G (Algebra.ofId ℝ ℂ) x = z := by
  let e := complexEvaluation G z
  let r : Γ(G, ⊤) →+* ℝ :=
    { toFun := fun a ↦ (e a).re
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [Complex.mul_re, show (e a).im = 0 from hz a]
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  let i : CommRingCat.of ℝ ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (algebraMap ℝ ℂ)
  let r' : Γ(G, ⊤) ⟶ CommRingCat.of ℝ := CommRingCat.ofHom r
  have hri : r' ≫ i = CommRingCat.ofHom e := by
    ext a
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hz a))
  let b := (Scheme.ΓSpecIso (.of ℝ)).inv ≫ (G ↘ Spec (.of ℝ)).appTop
  have hb : b ≫ CommRingCat.ofHom e = i := by
    let z' : Spec (.of ℂ) ⟶ G := z.left
    have h := Over.w z
    change z' ≫ (G ↘ Spec (.of ℝ)) = Spec.map i at h
    change b ≫ z'.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom = i
    rw [← Category.assoc, Category.assoc (f := (Scheme.ΓSpecIso (.of ℝ)).inv),
      ← Scheme.Hom.comp_appTop, h, Category.assoc, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  have : Mono i := ConcreteCategory.mono_of_injective i Complex.ofReal_injective
  have hbr : b ≫ r' = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hri, hb, Category.id_comp]
  let x : points ℝ G ℝ := Over.homMk (Spec.map r' ≫ G.isoSpec.inv) (by
    change (Spec.map r' ≫ G.isoSpec.inv) ≫ (G ↘ Spec (.of ℝ)) = _
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp, ← Spec.map_comp]
    change Spec.map (b ≫ r') = Spec.map _
    rw [hbr]
    rfl)
  have hx (a : Γ(G, ⊤)) : realPointsEvaluation G x a = r a := by
    change (((Spec.map r' ≫ G.isoSpec.inv).appTop) ≫
      (Scheme.ΓSpecIso (.of ℝ)).hom) a = r' a
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
    have hi : G.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(G, ⊤)).hom = 𝟙 _ := by
      rw [← G.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop, G.toSpecΓ_isoSpec_inv]
      simp
    rw [hi, Category.id_comp]
  refine ⟨x, complexEvaluation_injective G (RingHom.ext fun a ↦ ?_)⟩
  rw [complexEvaluation_ofReal, hx]
  exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hz a))

private theorem isClosedEmbedding_realPoints_complexPoints [IsAffine G] :
    IsClosedEmbedding (points.map ℝ G (Algebra.ofId ℝ ℂ)) := by
  let j := points.map ℝ G (Algebra.ofId ℝ ℂ)
  have hval : Continuous (fun z : points ℝ G ℂ ↦ fun a ↦ complexEvaluation G z a) :=
    continuous_induced_dom
  have hj : Continuous j := by
    change @Continuous _ _ _ (TopologicalSpace.induced
      (fun z a ↦ complexEvaluation G z a) inferInstance) j
    rw [continuous_induced_rng, continuous_pi_iff]
    intro a
    simp only [j, Function.comp_apply, complexEvaluation_ofReal]
    exact Complex.continuous_ofReal.comp (continuous_realPointsEvaluation G a)
  have hre : Continuous (fun z : points ℝ G ℂ ↦ fun a ↦ (complexEvaluation G z a).re) :=
    continuous_pi fun a ↦ Complex.continuous_re.comp ((continuous_apply a).comp hval)
  have hcomp : (fun z : points ℝ G ℂ ↦ fun a ↦ (complexEvaluation G z a).re) ∘ j =
      realPointsEvaluation G := by
    ext x a
    simp [j, complexEvaluation_ofReal]
  have hind := (realPointsEvaluation_injective G).isEmbedding_induced
  have hj' : IsEmbedding j := by
    refine ⟨IsInducing.of_comp hj hre (by rw [hcomp]; exact hind.isInducing), ?_⟩
    intro x y h
    apply hind.injective
    rw [← hcomp]
    exact congrArg (fun z : points ℝ G ℂ ↦ fun a ↦ (complexEvaluation G z a).re) h
  refine ⟨hj', ?_⟩
  have hrange : Set.range j = ⋂ a : Γ(G, ⊤), {z | (complexEvaluation G z a).im = 0} := by
    ext z
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ a
      rw [complexEvaluation_ofReal, Complex.ofReal_im]
    · exact exists_realPoint_of_im_zero G z
  rw [hrange]
  exact isClosed_iInter fun a ↦
    isClosed_eq (Complex.continuous_im.comp ((continuous_apply a).comp hval)) continuous_const

/-- The fixed subgroup on real points is compact when the corresponding real form is compact. -/
theorem cartanFixedSubgroup_compactSpace_of_compact_realForm [IsAffine G]
    (f : Scheme.asOver G (Spec (.of ℝ)) ⟶ Scheme.asOver G (Spec (.of ℝ)))
    (θ : MulAut (points ℝ G ℝ)) (hθ : ∀ x, θ x = x ≫ f)
    (hcompact : IsCompact {z : points ℝ G ℂ | z ≫ f = points.map ℝ G Complex.conjAe.toAlgHom z}) :
    CompactSpace (cartanFixedSubgroup θ) := by
  let j := points.map ℝ G (Algebra.ofId ℝ ℂ)
  have hjconj (x : points ℝ G ℝ) : points.map ℝ G Complex.conjAe.toAlgHom (j x) = j x := by
    apply complexEvaluation_injective G
    ext a
    rw [complexEvaluation_conj]
    simp [j, complexEvaluation_ofReal]
  have hs : (cartanFixedSubgroup θ : Set (points ℝ G ℝ)) =
      j ⁻¹' {z | z ≫ f = points.map ℝ G Complex.conjAe.toAlgHom z} := by
    ext x
    change θ x = x ↔ j x ≫ f = points.map ℝ G Complex.conjAe.toAlgHom (j x)
    rw [hjconj, ← show j (θ x) = j x ≫ f by
      simp only [j, points.map, hθ, Category.assoc]]
    exact (isClosedEmbedding_realPoints_complexPoints G).injective.eq_iff.symm
  apply (isCompact_iff_compactSpace (s := (cartanFixedSubgroup θ : Set (points ℝ G ℝ)))).mp
  rw [hs]
  exact (isClosedEmbedding_realPoints_complexPoints G).isProperMap.isCompact_preimage hcompact

end CompactRealForm

end Langlands.RealCoveringGroups
