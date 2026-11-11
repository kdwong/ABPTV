import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationScheme
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-!
# Multiplication of the opposite specialization kernel and the filtration group

The home entry is `unitary_shimura.cocharacter_conjugation`.
The matrix entry conditions imply universal injectivity of multiplication.
For dominant multiplication, translation of closed points then gives
irreducibility of the product over an algebraically closed field.
-/

open Set TopologicalSpace

namespace Langlands.RealCoveringGroups

/-- If a continuous injective map has dense image in an irreducible space
and equivariant homeomorphisms act transitively on the closed points of its
Noetherian Jacobson source, then the source is irreducible.
-/
private theorem irreducibleSpace_of_denseRange_injective_of_closedPointTranslations
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    [IrreducibleSpace Y] [QuasiSober Y] [T0Space Y]
    (f : X → Y) (hf : Continuous f) (hd : DenseRange f) (hi : Function.Injective f)
    (htrans : ∀ x ∈ closedPoints X, ∀ y ∈ closedPoints X,
      ∃ (a : X ≃ₜ X) (b : Y ≃ₜ Y), a x = y ∧ ∀ z, f (a z) = b (f z)) :
    IrreducibleSpace X := by
  classical
  let cs := NoetherianSpace.finite_irreducibleComponents (α := X).toFinset
  let ds := cs.image (fun C ↦ closure (f '' C))
  have hcs : (↑cs : Set (Set X)) = irreducibleComponents X := Set.Finite.coe_toFinset _
  have hclosed : ∀ D ∈ ds, IsClosed D := by
    intro D hD
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hD
    exact isClosed_closure
  have hcover : (univ : Set Y) ⊆ ⋃₀ (↑ds : Set (Set Y)) := by
    rw [← hd.closure_range, Set.sUnion_eq_biUnion]
    apply closure_minimal
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      have hC' : C ∈ cs := by change C ∈ (↑cs : Set (Set X)); rwa [hcs]
      exact mem_iUnion₂.mpr
        ⟨closure (f '' C), Finset.mem_image.mpr ⟨C, hC', rfl⟩, subset_closure ⟨x, hxC, rfl⟩⟩
    · exact ds.finite_toSet.isClosed_biUnion hclosed
  obtain ⟨D, hD, hall⟩ := (isIrreducible_iff_sUnion_isClosed.mp
    ((irreducibleSpace_def Y).mp inferInstance)) ds hclosed hcover
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  have hC' : C ∈ irreducibleComponents X := by rw [← hcs]; exact hC
  have hCc := isClosed_of_mem_irreducibleComponents C hC'
  let ξ := hC'.1.genericPoint
  have hξ : IsGenericPoint ξ C := hC'.1.isGenericPoint_genericPoint hCc
  have hfξ : IsGenericPoint (f ξ) (univ : Set Y) := by
    rw [show (univ : Set Y) = closure (f '' C) from hall.antisymm (subset_univ _)]
    exact hξ.image hf
  obtain ⟨U, hU, hUne, hUC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC'
  obtain ⟨x, hxU, hxc⟩ := nonempty_inter_closedPoints hUne hU.isLocallyClosed
  have hclosedPts : closedPoints X ⊆ C := by
    intro y hyc
    obtain ⟨a, b, hxy, he⟩ := htrans x hxc y hyc
    have hb : IsGenericPoint (b (f ξ)) (univ : Set Y) := by
      have hb := hfξ.image b.continuous
      rwa [image_univ, b.surjective.range_eq, closure_univ] at hb
    have hfix : a ξ = ξ := hi ((he ξ).trans (hb.eq hfξ))
    have ha := hξ.image a.continuous
    rw [hfix] at ha
    have hCa : closure (a '' C) = C := ha.def.symm.trans hξ.def
    rw [← hCa, ← hxy]
    exact subset_closure ⟨x, hUC hxU, rfl⟩
  have hCuniv : C = univ := by
    apply (subset_univ C).antisymm
    rw [← closure_closedPoints]
    exact closure_minimal hclosedPts hCc
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (univ : Set X)
  rw [← hCuniv]
  exact hC'.1

end Langlands.RealCoveringGroups

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open Scheme
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
private def mulLeftIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A : C} [GrpObj A] (a : 𝟙_ C ⟶ A) : A ≅ A where
  hom := (toUnit A ≫ a) * 𝟙 A
  inv := (toUnit A ≫ a⁻¹) * 𝟙 A
  hom_inv_id := by
    rw [MonObj.comp_mul, comp_toUnit_assoc, Category.comp_id, ← mul_assoc,
      ← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one, one_mul]
  inv_hom_id := by
    rw [MonObj.comp_mul, comp_toUnit_assoc, Category.comp_id, ← mul_assoc,
      ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, one_mul]

private theorem comp_mulLeftIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A T : C} [GrpObj A] (p : T ⟶ A) (u : 𝟙_ C ⟶ A) :
    p ≫ (mulLeftIso u).hom = (toUnit T ≫ u) * p := by
  change p ≫ ((toUnit A ≫ u) * 𝟙 A) = _
  rw [MonObj.comp_mul, comp_toUnit_assoc, Category.comp_id]

private theorem comp_mulRightIso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A T : C} [GrpObj A] (p : T ⟶ A) (v : 𝟙_ C ⟶ A) :
    p ≫ (GrpObj.mulRight v).hom = p * (toUnit T ≫ v) := by
  change p ≫ (𝟙 A * (toUnit A ≫ v)) = _
  rw [MonObj.comp_mul, comp_toUnit_assoc, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If multiplication of two algebraic subgroups is dominant and injective
on the underlying scheme points over an algebraically closed field, then
the scheme product is irreducible.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem irreducibleSpace_of_dominant_injective_subgroup_multiplication
    {k : Type*} [Field k] [IsAlgClosed k]
    {U P G : Grp (Over (Spec (.of k)))}
    (i : U ⟶ G) (j : P ⟶ G)
    [IrreducibleSpace G.X.left] [NoetherianSpace (U.X ⊗ P.X).left]
    [LocallyOfFiniteType (U.X ⊗ P.X).hom] :
    let f : U.X ⊗ P.X ⟶ G.X :=
      (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
    IsDominant f.left → Function.Injective f.left → IrreducibleSpace (U.X ⊗ P.X).left := by
  intro f hd hi
  let D := U.X ⊗ P.X
  let : JacobsonSpace D.left := LocallyOfFiniteType.jacobsonSpace D.hom
  apply irreducibleSpace_of_denseRange_injective_of_closedPointTranslations
    f.left f.left.continuous hd.denseRange hi
  intro x hx y hy
  let x' : 𝟙_ _ ⟶ D := Over.homMk _ ((pointEquivClosedPoint D.hom).symm ⟨x, hx⟩).2
  let y' : 𝟙_ _ ⟶ D := Over.homMk _ ((pointEquivClosedPoint D.hom).symm ⟨y, hy⟩).2
  let u : 𝟙_ _ ⟶ U.X := (y' ≫ fst U.X P.X) * (x' ≫ fst U.X P.X)⁻¹
  let v : 𝟙_ _ ⟶ P.X := (x' ≫ snd U.X P.X)⁻¹ * (y' ≫ snd U.X P.X)
  let a := MonoidalCategory.tensorIso (mulLeftIso u) (GrpObj.mulRight v)
  let b := mulLeftIso (u ≫ i.hom.hom) ≪≫ GrpObj.mulRight (v ≫ j.hom.hom)
  have haU : a.hom ≫ fst U.X P.X = fst U.X P.X ≫ (mulLeftIso u).hom :=
    tensorHom_fst _ _
  have haP : a.hom ≫ snd U.X P.X = snd U.X P.X ≫ (GrpObj.mulRight v).hom :=
    tensorHom_snd _ _
  have hxy : x' ≫ a.hom = y' := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, haU, ← Category.assoc, comp_mulLeftIso, toUnit_unit, Category.id_comp]
      change u * (x' ≫ fst U.X P.X) = _
      dsimp only [u]
      group
    · rw [Category.assoc, haP, ← Category.assoc, comp_mulRightIso, toUnit_unit, Category.id_comp]
      change (x' ≫ snd U.X P.X) * v = _
      dsimp only [v]
      group
  have hfb : a.hom ≫ f = f ≫ b.hom := by
    change a.hom ≫ f =
      f ≫ ((mulLeftIso (u ≫ i.hom.hom)).hom ≫ (GrpObj.mulRight (v ≫ j.hom.hom)).hom)
    rw [← Category.assoc, comp_mulRightIso, comp_mulLeftIso]
    simp only [f, MonObj.comp_mul, ← Category.assoc, haU, haP,
      comp_mulLeftIso, comp_mulRightIso, MonObj.mul_comp]
    group
  refine ⟨a.hom.left.homeomorph, b.hom.left.homeomorph, ?_, fun z ↦ ?_⟩
  · change a.hom.left x = y
    have hxval : x'.left (IsLocalRing.closedPoint k) = x :=
      congrArg Subtype.val ((pointEquivClosedPoint D.hom).apply_symm_apply ⟨x, hx⟩)
    have hyval : y'.left (IsLocalRing.closedPoint k) = y :=
      congrArg Subtype.val ((pointEquivClosedPoint D.hom).apply_symm_apply ⟨y, hy⟩)
    have hEval : (x'.left ≫ a.hom.left) (IsLocalRing.closedPoint k) =
        y'.left (IsLocalRing.closedPoint k) :=
      congrArg (fun q : 𝟙_ _ ⟶ D ↦ q.left (IsLocalRing.closedPoint k)) hxy
    rw [Scheme.Hom.comp_apply, hxval, hyval] at hEval
    exact hEval
  · change f.left (a.hom.left z) = b.hom.left (f.left z)
    simpa only [Over.comp_left, Scheme.Hom.comp_apply] using congr(($hfb).left z)

open CategoryTheory.Limits Opposite TauCeti Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

local instance oppositeProductOver (G : Grp (Over S)) : G.X.left.Over S := ⟨G.X.hom⟩
local instance oppositeProductGrpObj (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The opposite specialization kernel and the positive filtration subgroup
meet trivially on the points over every commutative real algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem disjoint_oppositeSpecializationKernel_filtration_points
    {G : Grp (Over S)} [IsAffine G.X.left] {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P Q : Subobject G)
    (hP : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (hQ : IsClosedSubgroupScheme G Q)
    (hQpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G Q (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f (-m) B)
    (r : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (Q : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ Q.arrow).hom.hom)) i k =
          if (-m) i = (-m) k then
            (generalLinearPointHom G.X.left n B f (x ≫ Q.arrow.hom.hom)) i k else 0)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    let K := (Q : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    Disjoint
      ((subgroupSchemePoints K U (specOver ℝ B)).map
        (((yonedaGrp.map Q.arrow).app (op (specOver ℝ B))).hom))
      (subgroupSchemePoints G P (specOver ℝ B)) := by
  classical
  dsimp only
  apply disjoint_iff_inf_le.mpr
  intro z hz
  rw [Subgroup.mem_inf] at hz
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hz.1
  let x := y ≫ Q.arrow.hom.hom
  have hpos : x ∈ cocharacterFiltrationAlgebraPoints f m B := by
    rw [← hP]
    exact hz.2
  have hneg := ((cocharacterFiltrationScheme_specializationKernel f (-m) Q hQ hQpoints r hr).2.2
    B y).mp hy
  change x = 1
  apply injective_generalLinearPointHom G.X.left n B f
  rw [map_one]
  apply Units.ext
  ext i k
  by_cases h : m k ≤ m i
  · exact hneg i k (by simpa only [Pi.neg_apply, neg_le_neg_iff] using h)
  · have hlt : m i < m k := lt_of_not_ge h
    have hzero : generalLinearPointHom G.X.left n B f x i k = 0 := hpos (neg_lt_neg hlt)
    have hne : i ≠ k := fun e ↦ (ne_of_lt hlt) (congrArg m e)
    change _ = (1 : Matrix (Fin n) (Fin n) B) i k
    rw [Matrix.one_apply_ne hne]
    exact hzero

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- If two subgroup inclusions have disjoint images on all field-valued
points, their multiplication morphism is universally injective.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem universallyInjective_subgroupMultiplication_of_disjoint
    {U P G : Grp (Over S)} (i : U ⟶ G) (j : P ⟶ G)
    [Mono i.hom.hom] [Mono j.hom.hom]
    (h : ∀ (B : Type) [Field B] [Algebra ℝ B],
      Disjoint (((yonedaGrp.map i).app (op (specOver ℝ B))).hom).range
        (((yonedaGrp.map j).app (op (specOver ℝ B))).hom).range) :
    let f : U.X ⊗ P.X ⟶ G.X :=
      (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
    UniversallyInjective f.left := by
  dsimp only
  let D := U.X ⊗ P.X
  let f : D ⟶ G.X := (fst U.X P.X ≫ i.hom.hom) * (snd U.X P.X ≫ j.hom.hom)
  change UniversallyInjective f.left
  apply ((tfae_universallyInjective (f := f.left)).out 0 1).mpr
  intro B _ x y hxy
  change x ≫ f.left = y ≫ f.left at hxy
  have hb : x ≫ D.hom = y ≫ D.hom := by
    rw [← Over.w f, ← Category.assoc, ← Category.assoc, hxy]
  obtain ⟨a, ha⟩ := Spec.map_surjective (x ≫ D.hom)
  algebraize [a.hom]
  let T := specOver ℝ B
  let x' : T ⟶ D := Over.homMk x ha.symm
  let y' : T ⟶ D := Over.homMk y (hb.symm.trans ha.symm)
  have h' : x' ≫ f = y' ≫ f := Over.OverMorphism.ext hxy
  let I : (T ⟶ U.X) →* (T ⟶ G.X) := ((yonedaGrp.map i).app (op T)).hom
  let J : (T ⟶ P.X) →* (T ⟶ G.X) := ((yonedaGrp.map j).app (op T)).hom
  let u := x' ≫ fst U.X P.X
  let u' := y' ≫ fst U.X P.X
  let p := x' ≫ snd U.X P.X
  let p' := y' ≫ snd U.X P.X
  have hm : I u * J p = I u' * J p' := by
    change (u ≫ i.hom.hom) * (p ≫ j.hom.hom) = (u' ≫ i.hom.hom) * (p' ≫ j.hom.hom)
    simpa only [f, u, u', p, p', MonObj.comp_mul, ← Category.assoc] using h'
  have he : I (u'⁻¹ * u) = J (p' * p⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_inv]
    calc
      _ = (I u')⁻¹ * (I u * J p) * (J p)⁻¹ := by group
      _ = _ := by rw [hm]; group
  have hmem : I (u'⁻¹ * u) ∈ I.range ⊓ J.range :=
    ⟨⟨_, rfl⟩, ⟨_, he.symm⟩⟩
  have h1 : I (u'⁻¹ * u) = 1 := (disjoint_iff_inf_le.mp (h B)) hmem
  have hu : u = u' := by
    have heq : u'⁻¹ * u = 1 := (cancel_mono i.hom.hom).mp
      (show I (u'⁻¹ * u) = I 1 by rw [map_one, h1])
    exact (inv_mul_eq_one.mp heq).symm
  have hp : p = p' := by
    apply (cancel_mono j.hom.hom).mp
    change J p = J p'
    apply mul_left_cancel (a := I u')
    rwa [hu] at hm
  have hEq : x' = y' := CartesianMonoidalCategory.hom_ext x' y' hu hp
  exact congrArg (fun z : T ⟶ D ↦ z.left) hEq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Multiplication of the opposite specialization kernel and the positive
filtration subgroup is universally injective on their product scheme.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem universallyInjective_oppositeSpecializationKernel_mul_filtration
    {G : Grp (Over S)} [IsAffine G.X.left] {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P Q : Subobject G)
    (hP : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (hQ : IsClosedSubgroupScheme G Q)
    (hQpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G Q (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f (-m) B)
    (r : (Q : Grp (Over S)) ⟶ (Q : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (Q : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ Q.arrow).hom.hom)) i k =
          if (-m) i = (-m) k then
            (generalLinearPointHom G.X.left n B f (x ≫ Q.arrow.hom.hom)) i k else 0) :
    let K := (Q : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let N := (U : Grp (Over S))
    let M := (P : Grp (Over S))
    let p : N.X ⊗ M.X ⟶ G.X :=
      (fst N.X M.X ≫ (U.arrow ≫ Q.arrow).hom.hom) * (snd N.X M.X ≫ P.arrow.hom.hom)
    UniversallyInjective p.left := by
  dsimp only
  let K := (Q : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let i := U.arrow ≫ Q.arrow
  let : Mono i.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map i))
  let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map P.arrow))
  apply universallyInjective_subgroupMultiplication_of_disjoint i P.arrow
  intro B _ _
  let T := specOver ℝ B
  let i₁ := ((yonedaGrp.map U.arrow).app (op T)).hom
  let i₂ := ((yonedaGrp.map Q.arrow).app (op T)).hom
  change Disjoint (i₂.comp i₁).range (subgroupSchemePoints G P T)
  rw [MonoidHom.range_comp]
  exact disjoint_oppositeSpecializationKernel_filtration_points f m P Q hP hQ hQpoints r hr B


end Langlands.RealCoveringGroups
