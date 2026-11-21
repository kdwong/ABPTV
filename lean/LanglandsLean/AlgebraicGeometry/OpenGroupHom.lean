import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Surjectivity of open group homomorphisms

The image on closed points is a subgroup. Translations of the open
image give its complement by the Jacobson property.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open scoped CategoryTheory.MonObj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

namespace Langlands.AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

local notation "S" => Spec (CommRingCat.of k)

section AlgebraicallyClosed

variable [IsAlgClosed k]

local notation "P" => 𝟙_ (Over S)
local notation "ev" p:arg => (Over.Hom.left p (IsLocalRing.closedPoint k))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_eval_eq_of_closedPoint (X : Over S) [LocallyOfFiniteType X.hom]
    {x : X.left} (hx : x ∈ closedPoints X.left) :
    ∃ p : P ⟶ X, ev p = x := by
  refine ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx), ?_⟩
  exact pointOfClosedPoint_apply X.hom x hx _

set_option backward.isDefEq.respectTransparency false in
private theorem eval_injective (X : Over S) [LocallyOfFiniteType X.hom] :
    Function.Injective (fun p : P ⟶ X ↦ ev p) := by
  intro a b hab
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq X.hom (Over.w a) (Over.w b) hab

set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed k] in
private theorem mulRight_eval (H : Grp (Over S)) (a b : P ⟶ H.X) :
    (GrpObj.mulRight b).hom.left (ev a) = ev (a * b) := by
  have h : a ≫ (GrpObj.mulRight b).hom = a * b := by
    change a ≫ lift (𝟙 H.X) (toUnit H.X ≫ b) ≫ μ[H.X] = lift a b ≫ μ[H.X]
    simp only [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  exact congrArg (fun p : P ⟶ H.X ↦ ev p) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An open homomorphism between locally finite type group schemes over an
algebraically closed field is surjective if the target is connected.

Blueprint: affine_group_schemes.open_group_hom
-/
theorem surjective_of_isOpenMap_groupHom_of_isAlgClosed (G H : Grp (Over S))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [ConnectedSpace H.X.left] (f : G ⟶ H) (hf : IsOpenMap f.hom.hom.left) :
    Surjective f.hom.hom.left := by
  let F : (P ⟶ G.X) →* (P ⟶ H.X) := ((yonedaGrp.map f).app (op P)).hom
  let U : Set H.X.left := Set.range f.hom.hom.left
  have hU : IsOpen U := by
    simpa only [U, Set.image_univ] using hf Set.univ isOpen_univ
  let : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
  let : JacobsonSpace H.X.left := LocallyOfFiniteType.jacobsonSpace H.X.hom
  have hF (a : P ⟶ G.X) : ev (F a) = f.hom.hom.left (ev a) := rfl
  have hmem (a : P ⟶ G.X) : ev (F a) ∈ U := ⟨ev a, (hF a).symm⟩
  have hlift {x : H.X.left} (hx : x ∈ U) (hxc : x ∈ closedPoints H.X.left) :
      ∃ a : P ⟶ G.X, ev (F a) = x := by
    have hn : (f.hom.hom.left ⁻¹' {x}).Nonempty := by
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Set.mem_singleton_iff.mpr hy⟩
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hn
      ((mem_closedPoints_iff.mp hxc).preimage f.hom.hom.left.continuous).isLocallyClosed
    obtain ⟨a, ha⟩ := exists_eval_eq_of_closedPoint G.X hyc
    exact ⟨a, (hF a).trans (ha ▸ Set.mem_singleton_iff.mp hy)⟩
  have he : ev (1 : P ⟶ H.X) ∈ U := by simpa only [map_one] using hmem 1
  let T (b : P ⟶ H.X) := ((Over.forget S).mapIso (GrpObj.mulRight b))
  let V : Set H.X.left := ⋃ b : {b : P ⟶ H.X // ev b ∉ U}, (T b.1).hom '' U
  have hV : IsOpen V := isOpen_iUnion fun b ↦ (T b.1).hom.isOpenMap U hU
  have huv : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hn
    obtain ⟨z, ⟨hz, hzV⟩, hzc⟩ := nonempty_inter_closedPoints hn (hU.inter hV).isLocallyClosed
    obtain ⟨b, x, hx, hxz⟩ := Set.mem_iUnion.mp hzV
    have hxc : x ∈ closedPoints H.X.left := by
      apply preimage_closedPoints_subset (T b.1).hom.isOpenEmbedding.injective
        (T b.1).hom.continuous
      change (T b.1).hom x ∈ closedPoints H.X.left
      rw [hxz]
      exact hzc
    obtain ⟨a, ha⟩ := hlift hx hxc
    obtain ⟨c, hc⟩ := hlift hz hzc
    have hab : F a * b.1 = F c := by
      apply eval_injective H.X
      exact (mulRight_eval H (F a) b.1).symm.trans
        ((congrArg (fun y : H.X.left ↦ (T b.1).hom y) ha).trans (hxz.trans hc.symm))
    have hb : b.1 = F (a⁻¹ * c) := by
      rw [map_mul, map_inv, ← hab, inv_mul_cancel_left]
    exact b.2 (hb ▸ hmem (a⁻¹ * c))
  have hcov : U ∪ V = Set.univ := by
    rw [← Set.compl_empty_iff, ← Set.not_nonempty_iff_eq_empty]
    intro hn
    obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hn
      (hU.union hV).isClosed_compl.isLocallyClosed
    obtain ⟨b, hb⟩ := exists_eval_eq_of_closedPoint H.X hxc
    have hbU : ev b ∉ U := fun hm ↦ hx (Or.inl (hb ▸ hm))
    apply hx
    right
    apply Set.mem_iUnion.mpr
    exact ⟨⟨b, hbU⟩, ev (1 : P ⟶ H.X), he,
      (mulRight_eval H 1 b).trans ((congrArg (fun p : P ⟶ H.X ↦ ev p) (one_mul b)).trans hb)⟩
  have hcompl : Uᶜ = V := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxuv : x ∈ U ∪ V := hcov.symm ▸ Set.mem_univ x
      exact hxuv.resolve_left hx
    · exact Set.disjoint_left.mp huv.symm
  have hclopen : IsClopen U := ⟨isOpen_compl_iff.mp (hcompl.symm ▸ hV), hU⟩
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ U := (hclopen.eq_univ ⟨_, he⟩).symm ▸ Set.mem_univ x
  exact hx

end AlgebraicallyClosed

set_option backward.isDefEq.respectTransparency false in
/-- A universally open homomorphism between locally finite type group schemes
over a field is surjective if the target is geometrically connected.

Blueprint: affine_group_schemes.open_group_hom
-/
theorem surjective_of_universallyOpen_groupHom (G H : Grp (Over S))
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [GeometricallyConnected H.X.hom] (f : G ⟶ H) [UniversallyOpen f.hom.hom.left] :
    Surjective f.hom.hom.left := by
  let K := AlgebraicClosure k
  let i : Spec (CommRingCat.of K : CommRingCat.{u}) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := (Over.pullback i).mapGrp
  let G' := F.obj G
  let H' := F.obj H
  let f' : G' ⟶ H' := F.map f
  let : LocallyOfFiniteType G'.X.hom :=
    MorphismProperty.baseChange_obj (P := @LocallyOfFiniteType) i G.X inferInstance
  let : LocallyOfFiniteType H'.X.hom :=
    MorphismProperty.baseChange_obj (P := @LocallyOfFiniteType) i H.X inferInstance
  let : ConnectedSpace H'.X.left :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback H.X.hom i)
  let : UniversallyOpen f'.hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @UniversallyOpen) i f.hom.hom inferInstance
  let : Surjective f'.hom.hom.left :=
    surjective_of_isOpenMap_groupHom_of_isAlgClosed G' H' f' f'.hom.hom.left.isOpenMap
  have h : f'.hom.hom.left ≫ pullback.fst H.X.hom i =
      pullback.fst G.X.hom i ≫ f.hom.hom.left := by
    exact pullback.lift_fst _ _ _
  have : Surjective (pullback.fst G.X.hom i ≫ f.hom.hom.left) := h ▸ inferInstance
  exact Surjective.of_comp (pullback.fst G.X.hom i) f.hom.hom.left

end Langlands.AlgebraicGeometry
