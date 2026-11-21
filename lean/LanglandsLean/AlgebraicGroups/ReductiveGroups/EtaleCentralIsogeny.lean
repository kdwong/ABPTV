import LanglandsLean.AlgebraicGroups.ReductiveGroups.CentralIsogeny
import LanglandsLean.AlgebraicGeometry.OpenGroupHom
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Unramified.Finite

/-!
# Central isogenies from étale homomorphisms

The equalizer of the two multiplication orders with a kernel point
meets every connected fiber over the test scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.ReductiveGroups

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_eq_on_section {X T Y B : Scheme.{u}}
    (p : X ⟶ T) [GeometricallyConnected p] (s : T ⟶ X) (hs : s ≫ p = 𝟙 T)
    (q : Y ⟶ B) [Etale q] [IsSeparated q] (a b : X ⟶ Y)
    (hab : a ≫ q = b ≫ q) (h : s ≫ a = s ≫ b) : a = b := by
  let X' := Over.mk (a ≫ q)
  let Y' := Over.mk q
  let a' : X' ⟶ Y' := Over.homMk a
  let b' : X' ⟶ Y' := Over.homMk b hab.symm
  let i := equalizer.ι a' b'
  have : IsSeparated Y'.hom := inferInstanceAs (IsSeparated q)
  have : IsClosedImmersion i.left :=
    inferInstanceAs (IsClosedImmersion (equalizer.ι a' b').left)
  have : IsOpenImmersion i.left := by
    have hd : (prod.lift (𝟙 Y') (𝟙 Y')).left ≫ (Over.prodLeftIsoPullback Y' Y').hom =
        pullback.diagonal Y'.hom := by
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_fst, ← Over.comp_left,
          prod.lift_fst, Over.id_left, pullback.diagonal_fst]
      · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_snd, ← Over.comp_left,
          prod.lift_snd, Over.id_left, pullback.diagonal_snd]
    refine MorphismProperty.of_isPullback
      ((Limits.isPullback_equalizer_prod a' b').map (Over.forget _)).flip ?_
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsOpenImmersion _
      (Over.prodLeftIsoPullback Y' Y').hom]
    change IsOpenImmersion ((prod.lift (𝟙 Y') (𝟙 Y')).left ≫
      (Over.prodLeftIsoPullback Y' Y').hom)
    rw [hd]
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal q))
  let T' := Over.mk (s ≫ a ≫ q)
  let s' : T' ⟶ X' := Over.homMk s (Category.assoc _ _ _).symm
  let l := equalizer.lift s' (show s' ≫ a' = s' ≫ b' from Over.OverMorphism.ext h)
  have hl : l.left ≫ i.left = s :=
    congrArg (fun g : T' ⟶ X' ↦ g.left) (equalizer.lift_ι s' _)
  have hcl : IsClopen (Set.range i.left) :=
    ⟨i.left.isClosedEmbedding.isClosed_range, i.left.isOpenEmbedding.isOpen_range⟩
  have hsi (t : T) : s t ∈ Set.range i.left :=
    ⟨l.left t, congrArg (fun g : T ⟶ X ↦ g t) hl⟩
  have hsp (t : T) : p (s t) = t := congrArg (fun g : T ⟶ T ↦ g t) hs
  have : Surjective i.left := ⟨fun x ↦ by
    have hc := (p.isConnected_preimage_singleton (p x)).isPreconnected
    have hx := hc.subset_isClopen hcl
      ⟨s (p x), Set.mem_singleton_iff.mpr (hsp (p x)), hsi (p x)⟩
    exact hx (Set.mem_singleton (p x))⟩
  have : IsIso i.left := (isIso_iff_isOpenImmersion_and_surjective i.left).mpr
    ⟨inferInstance, inferInstance⟩
  exact (cancel_epi i.left).mp
    (congrArg (fun g : equalizer a' b' ⟶ Y' ↦ g.left) (equalizer.condition a' b'))

variable {k : Type u} [Field k]

local notation "Base" => Spec (CommRingCat.of k)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- An étale homomorphism from a geometrically connected affine group
has central kernel on the group of points of every test scheme.

Blueprint: reductive_groups.etale_central_isogeny
-/
theorem hasCentralKernel_of_etale {G H : Scheme.{u}} [G.Over Base] [H.Over Base]
    [GrpObj (G.asOver Base)] [GrpObj (H.asOver Base)] [GeometricallyConnected (G ↘ Base)]
    [IsAffine G] [IsAffine H] (f : G ⟶ H) [f.IsOver Base]
    [IsMonHom (f.asOver Base)] [Etale f] : HasCentralKernel (S := Base) f := by
  intro T x hx
  have hx' : x ≫ f.asOver Base = 1 := hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  let A := G.asOver Base
  let X := A ⨯ T
  let a : X ⟶ A := prod.fst
  let p : X ⟶ T := prod.snd
  let b : X ⟶ A := p ≫ x
  let s : T ⟶ X := prod.lift 1 (𝟙 T)
  let e := Over.prodLeftIsoPullback A T
  have hp : e.hom ≫ pullback.snd A.hom T.hom = p.left := Over.prodLeftIsoPullback_hom_snd A T
  have : GeometricallyConnected p.left := by
    rw [← hp]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr
      (inferInstanceAs (GeometricallyConnected (pullback.snd (G ↘ Base) T.hom)))
  have hb : b ≫ f.asOver Base = 1 := by
    rw [show b = p ≫ x from rfl, Category.assoc, hx', MonObj.comp_one]
  have hf : (a * b) ≫ f.asOver Base = (b * a) ≫ f.asOver Base := by
    simp only [MonObj.mul_comp, hb, mul_one, one_mul]
  have hsa : s ≫ a = 1 := prod.lift_fst _ _
  have hsp : s ≫ p = 𝟙 T := prod.lift_snd _ _
  have hsb : s ≫ b = x := by
    rw [show b = p ≫ x from rfl, ← Category.assoc, hsp, Category.id_comp]
  have hs : s ≫ (a * b) = s ≫ (b * a) := by
    simp only [MonObj.comp_mul, hsa, hsb, one_mul, mul_one]
  have he : a * b = b * a := by
    apply Over.OverMorphism.ext
    exact eq_of_eq_on_section p.left s.left (congrArg (fun g : T ⟶ T ↦ g.left) hsp)
      f (a * b).left (b * a).left (congrArg (fun g ↦ g.left) hf)
      (congrArg (fun g ↦ g.left) hs)
  let z : T ⟶ X := prod.lift y (𝟙 T)
  have hza : z ≫ a = y := prod.lift_fst _ _
  have hzb : z ≫ b = x := by
    change (prod.lift y (𝟙 T) ≫ prod.snd) ≫ x = x
    rw [prod.lift_snd, Category.id_comp]
  simpa only [MonObj.comp_mul, hza, hzb] using congrArg (fun g ↦ z ≫ g) he

set_option backward.isDefEq.respectTransparency false in
private theorem isFinite_of_etale_field {X : Scheme.{u}} [IsAffine X]
    (q : X ⟶ Base) [Etale q] : IsFinite q := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ q)
  have h : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  let : Algebra k Γ(X, ⊤) := φ.hom.toAlgebra
  have hφe : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp h
  let : Algebra.Etale k Γ(X, ⊤) := RingHom.etale_algebraMap.mp hφe
  let : Module.Finite k Γ(X, ⊤) :=
    Algebra.FormallyUnramified.finite_of_free k Γ(X, ⊤)
  have hfin : IsFinite (Spec.map φ) :=
    (IsFinite.SpecMap_iff φ).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  rw [hφ] at hfin
  exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite _ _).mp hfin

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem isFinite_of_isPullback_finite {X Y Z W : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine Z] [IsAffine W]
    {f : X ⟶ Y} {g : Z ⟶ Y} {u : W ⟶ X} {v : W ⟶ Z}
    (h : IsPullback u v f g) [Flat g] [Surjective g] [IsFinite v] : IsFinite f := by
  have hSpec : Surjective (Spec.map g.appTop) := by
    apply (MorphismProperty.cancel_right_of_respectsIso @Surjective _ Y.isoSpec.inv).mp
    rw [Scheme.isoSpec_inv_naturality]
    infer_instance
  have hff : g.appTop.hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨g.flat_appTop, hSpec.surj⟩
  let : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  let : Algebra Γ(Y, ⊤) Γ(Z, ⊤) := g.appTop.hom.toAlgebra
  let : Algebra Γ(X, ⊤) Γ(W, ⊤) := u.appTop.hom.toAlgebra
  let : Algebra Γ(Z, ⊤) Γ(W, ⊤) := v.appTop.hom.toAlgebra
  let : Algebra Γ(Y, ⊤) Γ(W, ⊤) := (u.appTop.hom.comp f.appTop.hom).toAlgebra
  let : IsScalarTower Γ(Y, ⊤) Γ(X, ⊤) Γ(W, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Γ(Y, ⊤) Γ(Z, ⊤) Γ(W, ⊤) := IsScalarTower.of_algebraMap_eq' (by
    change u.appTop.hom.comp f.appTop.hom = v.appTop.hom.comp g.appTop.hom
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      congrArg (fun t : W ⟶ Y ↦ t.appTop.hom) h.w)
  let : Algebra.IsPushout Γ(Y, ⊤) Γ(X, ⊤) Γ(Z, ⊤) Γ(W, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_appTop_of_isPullback h)
  apply (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mpr
  refine ⟨inferInstance, ?_⟩
  exact RingHom.Finite.codescendsAlong_faithfullyFlat hff v.finite_appTop

open scoped MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem isFinite_of_etale_surjective_groupHom (G H : Grp (Over Base))
    [IsAffine G.X.left] [IsAffine H.X.left] (f : G ⟶ H)
    [Etale f.hom.hom.left] [Surjective f.hom.hom.left] : IsFinite f.hom.hom.left := by
  let g := f.hom.hom
  let K := pullback g η[H.X]
  let i : K ⟶ G.X := pullback.fst g η[H.X]
  let r : K ⟶ 𝟙_ (Over Base) := pullback.snd g η[H.X]
  have hK := (IsPullback.of_hasPullback g η[H.X]).map (Over.forget Base)
  have hstr : K.hom = r.left := by simpa using (Over.w r).symm
  have hgE : Etale g.left := inferInstanceAs (Etale f.hom.hom.left)
  have hgA : IsAffineHom g.left := isAffineHom_of_isAffine _
  have : Etale K.hom := by
    rw [hstr]
    exact MorphismProperty.of_isPullback (P := @Etale) hK hgE
  have : IsAffineHom K.hom := by
    rw [hstr]
    exact MorphismProperty.of_isPullback (P := @IsAffineHom) hK hgA
  have : IsAffine K.left := isAffine_of_isAffineHom K.hom
  have : IsFinite K.hom := isFinite_of_etale_field K.hom
  let P := pullback g g
  let a : P ⟶ G.X := pullback.fst g g
  let b : P ⟶ G.X := pullback.snd g g
  have hab : a ≫ g = b ≫ g := pullback.condition
  have hi : i ≫ g = 1 := by
    change i ≫ g = toUnit K ≫ η[H.X]
    rw [← toUnit_unique r (toUnit K)]
    exact pullback.condition
  have hd : (b⁻¹ * a) ≫ g = toUnit P ≫ η[H.X] := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, hab, inv_mul_cancel]
    rfl
  let c : P ⟶ K := pullback.lift (b⁻¹ * a) (toUnit P) hd
  let I := G.X ⨯ K
  let j : I ⟶ G.X := prod.fst
  let l : I ⟶ K := prod.snd
  have hl : (j * (l ≫ i)) ≫ g = j ≫ g := by
    rw [MonObj.mul_comp, Category.assoc, hi, MonObj.comp_one, mul_one]
  let α : P ⟶ I := prod.lift b c
  let β : I ⟶ P := pullback.lift (j * (l ≫ i)) j hl
  have hαj : α ≫ j = b := prod.lift_fst _ _
  have hαl : α ≫ l = c := prod.lift_snd _ _
  have hβa : β ≫ a = j * (l ≫ i) := pullback.lift_fst _ _ _
  have hβb : β ≫ b = j := pullback.lift_snd _ _ _
  have hci : c ≫ i = b⁻¹ * a := pullback.lift_fst _ _ _
  have hαβ : α ≫ β = 𝟙 P := by
    apply pullback.hom_ext
    · rw [Category.assoc, hβa, MonObj.comp_mul, hαj, ← Category.assoc, hαl, hci,
        mul_inv_cancel_left, Category.id_comp]
    · rw [Category.assoc, hβb, hαj, Category.id_comp]
  have hβα : β ≫ α = 𝟙 I := by
    apply prod.hom_ext
    · rw [Category.assoc, hαj, hβb, Category.id_comp]
    · rw [Category.assoc, hαl, Category.id_comp]
      apply pullback.hom_ext
      · change (β ≫ c) ≫ i = l ≫ i
        rw [Category.assoc, hci, MonObj.comp_mul, GrpObj.comp_inv, hβa, hβb, inv_mul_cancel_left]
      · exact toUnit_unique _ _
  let e : P ≅ I := ⟨α, β, hαβ, hβα⟩
  have : IsFinite j.left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  have hP := (IsPullback.of_hasPullback g g).map (Over.forget Base)
  have : IsFinite b.left := by
    rw [← show ((Over.forget Base).mapIso e).hom ≫ j.left = b.left from
      congrArg (fun t : P ⟶ G.X ↦ t.left) hαj]
    infer_instance
  have : IsAffine P.left := isAffine_of_isAffineHom b.left
  exact isFinite_of_isPullback_finite (X := G.X.left) (Y := H.X.left) (Z := G.X.left)
    (W := P.left) (f := g.left) (g := g.left) (u := a.left) (v := b.left) hP

set_option backward.isDefEq.respectTransparency false in
/-- An étale homomorphism between geometrically connected affine algebraic
groups over a field is a central isogeny.

Blueprint: reductive_groups.etale_central_isogeny
-/
theorem isCentralIsogeny_of_etale {G H : Scheme.{u}} [G.Over Base] [H.Over Base]
    [GrpObj (G.asOver Base)] [GrpObj (H.asOver Base)] [IsAffine G] [IsAffine H]
    [LocallyOfFiniteType (G ↘ Base)] [LocallyOfFiniteType (H ↘ Base)]
    [GeometricallyConnected (G ↘ Base)] [GeometricallyConnected (H ↘ Base)]
    (f : G ⟶ H) [f.IsOver Base] [IsMonHom (f.asOver Base)] [Etale f] :
    IsCentralIsogeny (S := Base) f := by
  let G' := Grp.mk (G.asOver Base)
  let H' := Grp.mk (H.asOver Base)
  let F : G' ⟶ H' := Grp.homMk (f.asOver Base)
  let : IsAffine G'.X.left := inferInstanceAs (IsAffine G)
  let : IsAffine H'.X.left := inferInstanceAs (IsAffine H)
  let : LocallyOfFiniteType G'.X.hom := inferInstanceAs (LocallyOfFiniteType (G ↘ Base))
  let : LocallyOfFiniteType H'.X.hom := inferInstanceAs (LocallyOfFiniteType (H ↘ Base))
  let : GeometricallyConnected H'.X.hom := inferInstanceAs (GeometricallyConnected (H ↘ Base))
  let : Etale F.hom.hom.left := inferInstanceAs (Etale f)
  have hsurj : Surjective f :=
    Langlands.AlgebraicGeometry.surjective_of_universallyOpen_groupHom G' H' F
  let : Surjective F.hom.hom.left := hsurj
  have hfin : IsFinite f := isFinite_of_etale_surjective_groupHom G' H' F
  exact ⟨hfin, inferInstance, hsurj, hasCentralKernel_of_etale f⟩

section AlgebraicallyClosed

variable [IsAlgClosed k]

open scoped MonoidalCategory

local notation "Pt" => 𝟙_ (Over Base)
local notation "ev" p:arg => (Over.Hom.left p (IsLocalRing.closedPoint k))

set_option backward.isDefEq.respectTransparency false in
private theorem surjective_comp_of_surjective {X Y : Over Base}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [Surjective f.left] :
    Function.Surjective (fun p : Pt ⟶ X ↦ p ≫ f) := by
  intro b
  have hclosed : IsClosed {ev b} :=
    ((pointEquivClosedPoint Y.hom) ⟨b.left, Over.w b⟩).property
  let : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hx⟩ := f.left.surjective (ev b)
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (show (f.left ⁻¹' {ev b}).Nonempty from ⟨x, Set.mem_singleton_iff.mpr hx⟩)
    (hclosed.preimage f.left.continuous).isLocallyClosed
  let a : Pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom y hyc)
    (pointOfClosedPoint_comp X.hom y hyc)
  refine ⟨a, Over.OverMorphism.ext (ext_of_apply_closedPoint_eq Y.hom (Over.w (a ≫ f))
    (Over.w b) ?_)⟩
  change f.left (ev a) = ev b
  exact (congrArg f.left (pointOfClosedPoint_apply X.hom y hyc _)).trans
    (Set.mem_singleton_iff.mp hy)

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_comp_eq_on_field_points {X Y : Over Base} [IsReduced X.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (a b : X ⟶ Y) (h : ∀ p : Pt ⟶ X, p ≫ a = p ≫ b) : a = b := by
  have : LocallyOfFiniteType (a.left ≫ Y.hom) := Over.w a ▸ inferInstance
  apply Over.OverMorphism.ext
  refine ext_of_apply_eq Y.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    ((Over.w a).trans (Over.w b).symm)
  intro x _ hx
  let p : Pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
    (pointOfClosedPoint_comp X.hom x hx)
  have he := congrArg (fun g : Pt ⟶ Y ↦ ev g) (h p)
  change a.left (ev p) = b.left (ev p) at he
  rw [show ev p = x from pointOfClosedPoint_apply X.hom x hx _] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem mem_center_of_etale_of_image_mem_center (G H : Grp (Over Base))
    [IsAffine G.X.left] [IsAffine H.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [GeometricallyConnected G.X.hom]
    (f : G ⟶ H) [Etale f.hom.hom.left] (x : Pt ⟶ G.X)
    (hx : x ≫ f.hom.hom ∈ Subgroup.center (Pt ⟶ H.X)) :
    x ∈ Subgroup.center (Pt ⟶ G.X) := by
  let g := f.hom.hom
  let a : G.X ⟶ G.X := 𝟙 _
  let b : G.X ⟶ G.X := toUnit _ ≫ x
  let s : Pt ⟶ G.X := 1
  have hp (p : Pt ⟶ G.X) : p ≫ a = p := Category.comp_id p
  have hpx (p : Pt ⟶ G.X) : p ≫ b = x := by
    change p ≫ toUnit _ ≫ x = x
    rw [← Category.assoc, toUnit_unique (p ≫ toUnit _) (𝟙 Pt), Category.id_comp]
  have : IsSeparated H.X.hom := by
    let : IsAffineHom H.X.hom := isAffineHom_of_isAffine _
    infer_instance
  have hf : (a * b) ≫ g = (b * a) ≫ g := by
    apply eq_of_comp_eq_on_field_points
    intro p
    have hpc : (p * x) ≫ g = (x * p) ≫ g := by
      rw [MonObj.mul_comp, MonObj.mul_comp]
      exact Subgroup.mem_center_iff.mp hx (p ≫ g)
    simpa only [← Category.assoc p, MonObj.comp_mul, hp, hpx] using hpc
  have hs : s ≫ (a * b) = s ≫ (b * a) := by
    simp only [MonObj.comp_mul, hp, hpx, s, one_mul, mul_one]
  have : IsSeparated g.left := by
    let : IsAffineHom g.left := isAffineHom_of_isAffine _
    infer_instance
  have he : a * b = b * a := by
    apply Over.OverMorphism.ext
    exact eq_of_eq_on_section G.X.hom s.left (Over.w s) g.left
      (a * b).left (b * a).left (congrArg (fun u ↦ u.left) hf)
      (congrArg (fun u ↦ u.left) hs)
  apply Subgroup.mem_center_iff.mpr
  intro p
  simpa only [MonObj.comp_mul, hp, hpx] using congrArg (fun h ↦ p ≫ h) he

set_option backward.isDefEq.respectTransparency false in
/-- A central field-valued point of a reduced separated algebraic group
over an algebraically closed field is central after pullback to any test scheme.

Blueprint: reductive_groups.etale_isogeny_center
-/
theorem mem_center_comp_toUnit_of_mem_center (G : Grp (Over Base))
    [IsReduced G.X.left] [LocallyOfFiniteType G.X.hom] [IsSeparated G.X.hom]
    (x : Pt ⟶ G.X) (hx : x ∈ Subgroup.center (Pt ⟶ G.X)) (U : Over Base) :
    toUnit U ≫ x ∈ Subgroup.center (U ⟶ G.X) := by
  let a : G.X ⟶ G.X := 𝟙 _
  let b : G.X ⟶ G.X := toUnit _ ≫ x
  have hb {V : Over Base} (p : V ⟶ G.X) : p ≫ b = toUnit V ≫ x := by
    change p ≫ toUnit _ ≫ x = toUnit V ≫ x
    rw [← Category.assoc, toUnit_unique (p ≫ toUnit _) (toUnit V)]
  have he : a * b = b * a := by
    apply eq_of_comp_eq_on_field_points
    intro p
    simpa only [MonObj.comp_mul, a, Category.comp_id, hb, toUnit_unit, Category.id_comp] using
      (Subgroup.mem_center_iff.mp hx p)
  apply Subgroup.mem_center_iff.mpr
  intro p
  simpa only [MonObj.comp_mul, a, Category.comp_id, hb] using congrArg (fun g ↦ p ≫ g) he

set_option backward.isDefEq.respectTransparency false in
/-- A surjective étale homomorphism of affine algebraic groups over an
algebraically closed field, with geometrically connected reduced source,
maps the center of the group of field-valued points onto the target center.

Blueprint: reductive_groups.etale_isogeny_center
-/
theorem map_center_of_etale_surjective (G H : Grp (Over Base))
    [IsAffine G.X.left] [IsAffine H.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [GeometricallyConnected G.X.hom]
    (f : G ⟶ H) [Etale f.hom.hom.left] [Surjective f.hom.hom.left] :
    (Subgroup.center (Pt ⟶ G.X)).map (((yonedaGrp.map f).app (op Pt)).hom) =
      Subgroup.center (Pt ⟶ H.X) := by
  let F : (Pt ⟶ G.X) →* (Pt ⟶ H.X) := ((yonedaGrp.map f).app (op Pt)).hom
  have hsurj : Function.Surjective F := surjective_comp_of_surjective f.hom.hom
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    change F z * F x = F x * F z
    simpa only [map_mul] using congrArg F (Subgroup.mem_center_iff.mp hx z)
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, mem_center_of_etale_of_image_mem_center G H f x hy, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem isIso_of_etale_injective_points {X Y : Over Base}
    [LocallyOfFiniteType X.hom] (f : X ⟶ Y) [Etale f.left]
    [QuasiCompact f.left] [Surjective f.left]
    (hf : Function.Injective (fun a : Pt ⟶ X ↦ a ≫ f)) : IsIso f.left := by
  let q := f.left
  let A := pullback q q
  let a : A ⟶ X.left := pullback.fst q q
  let b : A ⟶ X.left := pullback.snd q q
  let p := a ≫ X.hom
  let : Etale a := inferInstanceAs (Etale (pullback.fst f.left f.left))
  let : LocallyOfFiniteType p :=
    MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance
  let : JacobsonSpace A := LocallyOfFiniteType.jacobsonSpace p
  have hq : q ≫ Y.hom = X.hom := Over.w f
  have hp : a ≫ X.hom = b ≫ X.hom := by
    simpa only [Category.assoc, hq] using
      congrArg (fun t : A ⟶ Y.left ↦ t ≫ Y.hom)
        (pullback.condition (f := q) (g := q))
  let d := pullback.diagonal q
  let : IsOpenImmersion d := inferInstanceAs (IsOpenImmersion (pullback.diagonal f.left))
  have hd {x : A} (hx : x ∈ closedPoints A) : x ∈ Set.range d := by
    let s := pointOfClosedPoint p x hx
    have hs : s ≫ p = 𝟙 Base := pointOfClosedPoint_comp p x hx
    let u : Pt ⟶ X := Over.homMk (s ≫ a) ((Category.assoc _ _ _).trans hs)
    let v : Pt ⟶ X := Over.homMk (s ≫ b) (by rw [Category.assoc, ← hp]; exact hs)
    have huv : u ≫ f = v ≫ f := by
      apply Over.OverMorphism.ext
      change (s ≫ a) ≫ q = (s ≫ b) ≫ q
      rw [Category.assoc, Category.assoc, pullback.condition]
    have he : s ≫ a = s ≫ b :=
      congrArg (fun t : Pt ⟶ X ↦ t.left) (hf huv)
    have hfac : (s ≫ a) ≫ d = s := by
      apply pullback.hom_ext
      · simp only [d, a, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · simpa only [d, b, Category.assoc, pullback.diagonal_snd, Category.comp_id] using he
    refine ⟨u.left (IsLocalRing.closedPoint k), ?_⟩
    exact (congrArg (fun t : Base ⟶ A ↦ t (IsLocalRing.closedPoint k)) hfac).trans
      (pointOfClosedPoint_apply p x hx _)
  have : Surjective d := ⟨fun x ↦ by
    by_contra h
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (show (Set.range d)ᶜ.Nonempty from ⟨x, h⟩)
      d.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
    exact hy (hd hyc)⟩
  have hIso : IsIso (pullback.diagonal f.left) :=
    (isIso_iff_isOpenImmersion_and_surjective d).mpr ⟨inferInstance, inferInstance⟩
  let : Mono f.left := (pullback.isIso_diagonal_iff f.left).mp hIso
  exact Flat.isIso_of_surjective_of_mono f.left

set_option backward.isDefEq.respectTransparency false in
/-- A surjective étale homomorphism over an algebraically closed field
is an isomorphism if its geometrically connected reduced source has finite
center on field points of order at most that of the target center. The
comparison of orders may use finiteness of the target center.

Blueprint: reductive_groups.etale_isogeny_center
-/
theorem isIso_of_etale_of_card_center_le_of_finite (G H : Grp (Over Base))
    [IsAffine G.X.left] [IsAffine H.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [GeometricallyConnected G.X.hom]
    (f : G ⟶ H) [Etale f.hom.hom.left] [Surjective f.hom.hom.left]
    [Finite (Subgroup.center (Pt ⟶ G.X))]
    (hcard : Finite (Subgroup.center (Pt ⟶ H.X)) → Nat.card (Subgroup.center (Pt ⟶ G.X)) ≤
      Nat.card (Subgroup.center (Pt ⟶ H.X))) : IsIso f.hom.hom.left := by
  let F : (Pt ⟶ G.X) →* (Pt ⟶ H.X) := ((yonedaGrp.map f).app (op Pt)).hom
  let Z := Subgroup.center (Pt ⟶ G.X)
  let Z' := Subgroup.center (Pt ⟶ H.X)
  have hz : Z.map F = Z' := map_center_of_etale_surjective G H f
  let e : Z → Z' := fun x ↦ ⟨F x.val, hz ▸ ⟨x.val, x.property, rfl⟩⟩
  have hes : Function.Surjective e := by
    intro y
    obtain ⟨x, hx, hxy⟩ : y.val ∈ Z.map F := hz.symm ▸ y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hei : Function.Injective e :=
    (hes.bijective_of_nat_card_le (hcard (Finite.of_surjective e hes))).injective
  have hFi : Function.Injective F := by
    apply (MonoidHom.ker_eq_bot_iff F).mp
    apply bot_unique
    intro x hx
    have hx' : F x = 1 := hx
    have hxZ : x ∈ Z :=
      mem_center_of_etale_of_image_mem_center G H f x (by
        change F x ∈ Z'
        rw [hx']
        exact Z'.one_mem)
    have hx1 : (⟨x, hxZ⟩ : Z) = 1 := hei (Subtype.ext (hx'.trans F.map_one.symm))
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx1)
  let : IsAffineHom f.hom.hom.left := isAffineHom_of_isAffine _
  exact isIso_of_etale_injective_points f.hom.hom hFi

/-- A surjective étale comparison is an isomorphism when the finite
source center has order at most that of the target center.

Blueprint: reductive_groups.etale_isogeny_center
-/
theorem isIso_of_etale_of_card_center_le (G H : Grp (Over Base))
    [IsAffine G.X.left] [IsAffine H.X.left] [IsReduced G.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [GeometricallyConnected G.X.hom]
    (f : G ⟶ H) [Etale f.hom.hom.left] [Surjective f.hom.hom.left]
    [Finite (Subgroup.center (Pt ⟶ G.X))]
    (hcard : Nat.card (Subgroup.center (Pt ⟶ G.X)) ≤
      Nat.card (Subgroup.center (Pt ⟶ H.X))) : IsIso f.hom.hom.left :=
  isIso_of_etale_of_card_center_le_of_finite G H f fun _ ↦ hcard

end AlgebraicallyClosed

end Langlands.ReductiveGroups
