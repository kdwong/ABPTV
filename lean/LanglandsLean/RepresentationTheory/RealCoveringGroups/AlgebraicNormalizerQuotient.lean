import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeRootMatrices
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # The real normalizer inside the complex normalizer quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

section DominantImages

open CategoryTheory.Limits TopologicalSpace
open scoped MonoidalCategory

/-- Two dominant morphisms from irreducible schemes locally of finite type over
an algebraically closed field have a common rational value.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_common_point_of_isDominant {k : Type*} [Field k] [IsAlgClosed k]
    {X Y Z : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Z) (g : Y ⟶ Z)
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IrreducibleSpace X.left] [IrreducibleSpace Y.left] [IrreducibleSpace Z.left]
    [IsDominant f.left] [IsDominant g.left] :
    ∃ x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      ∃ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y, x ≫ f = y ≫ g := by
  have genericImage {A B : Scheme} [IrreducibleSpace A] [IrreducibleSpace B]
      (h : A ⟶ B) [IsDominant h] : h (genericPoint A) = genericPoint B := by
    have hη := (genericPoint_spec A).image h.continuous
    rw [Set.image_univ, h.denseRange.closure_range] at hη
    exact hη.eq (genericPoint_spec B)
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f.left) (g := g.left) (genericPoint X.left) (genericPoint Y.left)
    ((genericImage f.left).trans (genericImage g.left).symm)
  let P := pullback f.left g.left
  let p : P ⟶ Spec (CommRingCat.of k) := pullback.fst f.left g.left ≫ X.hom
  let : LocallyOfFiniteType (g.left ≫ Z.hom) := Over.w g ▸ inferInstance
  let : LocallyOfFiniteType g.left := locallyOfFiniteType_of_comp g.left Z.hom
  let : LocallyOfFiniteType p := by dsimp only [p]; infer_instance
  let : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨w, _, hw⟩ :=
    nonempty_inter_closedPoints (⟨z, Set.mem_univ z⟩ : (Set.univ : Set P).Nonempty)
      isOpen_univ.isLocallyClosed
  let q := pointOfClosedPoint p w hw
  have hq : q ≫ p = 𝟙 _ := pointOfClosedPoint_comp p w hw
  let x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (q ≫ pullback.fst f.left g.left) (by rw [Category.assoc]; exact hq)
  let y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y :=
    Over.homMk (q ≫ pullback.snd f.left g.left) (by
      change (q ≫ pullback.snd f.left g.left) ≫ Y.hom = _
      rw [Category.assoc, ← Over.w g, ← pullback.condition_assoc, Over.w f]
      exact hq)
  refine ⟨x, y, Over.OverMorphism.ext ?_⟩
  change (q ≫ pullback.fst f.left g.left) ≫ f.left =
    (q ≫ pullback.snd f.left g.left) ≫ g.left
  rw [Category.assoc, Category.assoc, pullback.condition]

end DominantImages

section OppositeProducts

open scoped MonoidalCategory

private theorem mem_left_of_mul_of_mem_normalizer
    {H : Type*} [Group H] {T B U : Subgroup H} (hTB : T ≤ B)
    (hTU : T ≤ Subgroup.normalizer (U : Set H)) (hBU : Disjoint B U)
    (hcentral : ∀ u ∈ U, (∀ t ∈ T, Commute t u) → u = 1)
    {b u : H} (hb : b ∈ B) (hu : u ∈ U)
    (hn : b * u ∈ Subgroup.normalizer (T : Set H)) : b * u ∈ B := by
  have hcomm (t : H) (ht : t ∈ T) : Commute t u := by
    let d := (b * u) * t * (b * u)⁻¹
    have hd : d ∈ T := (Subgroup.mem_normalizer_iff.mp hn t).mp ht
    have he : (b * t)⁻¹ * (d * b) = (t⁻¹ * u * t) * u⁻¹ := by
      dsimp [d]
      group
    have hB : (b * t)⁻¹ * (d * b) ∈ B :=
      B.mul_mem (B.inv_mem (B.mul_mem hb (hTB ht))) (B.mul_mem (hTB hd) hb)
    have hU : (b * t)⁻¹ * (d * b) ∈ U := by
      rw [he]
      exact U.mul_mem ((Subgroup.mem_normalizer_iff''.mp (hTU ht) u).mp hu) (U.inv_mem hu)
    have h1 : (b * t)⁻¹ * (d * b) = 1 := Subgroup.mem_bot.mp (hBU.le_bot ⟨hB, hU⟩)
    have h2 : t⁻¹ * (u * t) = u := by
      rw [← mul_assoc]
      exact (mul_inv_eq_iff_eq_mul.mp (he.symm.trans h1)).trans (one_mul u)
    exact (inv_mul_eq_iff_eq_mul.mp h2).symm
  rwa [hcentral u hu hcomm, mul_one]

open MonObj in
set_option backward.isDefEq.respectTransparency false in
/-- A normalizer element preserving the positive subgroup belongs to the
torus if the product of the opposite subgroups is dominant. Here the
negative subgroup is the product of the torus and the negative unipotent
subgroup. Both unipotent subgroups are normalized by the torus, and have
trivial centralizer of the torus.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_torus_of_mem_normalizer_of_dominant_product {k : Type*} [Field k] [IsAlgClosed k]
    {X Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left] [IrreducibleSpace Z.left]
    (f : X ⟶ Z) [IsDominant f.left]
    (T B U V : Subgroup ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ Z))
    (hTB : T ≤ B) (hTU : T ≤ Subgroup.normalizer (U : Set _)) (hBU : Disjoint B U)
    (hTV : T ≤ Subgroup.normalizer (V : Set _)) (hdTV : Disjoint T V)
    (hcentralU : ∀ u ∈ U, (∀ t ∈ T, Commute t u) → u = 1)
    (hcentralV : ∀ v ∈ V, (∀ t ∈ T, Commute t v) → v = 1)
    (hB : ∀ b ∈ B, ∃ t ∈ T, ∃ v ∈ V, b = t * v)
    (hf : ∀ x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      ∃ b ∈ B, ∃ u ∈ U, x ≫ f = b * u)
    (n : (𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ Z)
    (hnT : n ∈ Subgroup.normalizer (T : Set _))
    (hnU : n ∈ Subgroup.normalizer (U : Set _)) : n ∈ T := by
  let r := GrpObj.mulRight n
  have : IsIso r.hom.left := Functor.map_isIso (Over.forget _) r.hom
  have : IsDominant (f ≫ r.hom).left := by
    rw [Over.comp_left]
    infer_instance
  obtain ⟨x, y, hxy⟩ := exists_common_point_of_isDominant f (f ≫ r.hom)
  obtain ⟨b₁, hb₁, u₁, hu₁, hx⟩ := hf x
  obtain ⟨b₂, hb₂, u₂, hu₂, hy⟩ := hf y
  have hmul : (y ≫ f) ≫ r.hom = (y ≫ f) * n := by
    simp [r, GrpObj.mulRight, comp_lift_assoc, comp_toUnit_assoc]
    rfl
  have h : b₁ * u₁ = b₂ * u₂ * n := by
    rw [← Category.assoc, hmul, hx, hy] at hxy
    exact hxy
  let b := b₂⁻¹ * b₁
  let u := u₁ * (n⁻¹ * u₂⁻¹ * n)
  have he : b * u = n := by
    dsimp [b, u]
    calc
      _ = b₂⁻¹ * (b₁ * u₁) * n⁻¹ * u₂⁻¹ * n := by group
      _ = n := by rw [h]; group
  have hb : b ∈ B := B.mul_mem (B.inv_mem hb₂) hb₁
  have hu : u ∈ U :=
    U.mul_mem hu₁ ((Subgroup.mem_normalizer_iff''.mp hnU _).mp (U.inv_mem hu₂))
  have hnB : n ∈ B :=
    he ▸ mem_left_of_mul_of_mem_normalizer hTB hTU hBU hcentralU hb hu (he.symm ▸ hnT)
  obtain ⟨t, ht, v, hv, rfl⟩ := hB n hnB
  exact mem_left_of_mul_of_mem_normalizer le_rfl hTV hdTV hcentralV ht hv hnT

open scoped Pointwise in
/-- In a faithful representation with a diagonal torus separating the weights,
opposite strict weight support gives the disjointness and centralizer conditions
for the dominant-product argument.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_torus_of_mem_normalizer_of_dominant_product_and_matrix_support
    {k : Type*} [Field k] [IsAlgClosed k]
    {X Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left] [IrreducibleSpace Z.left]
    (f : X ⟶ Z) [IsDominant f.left]
    (T U V : Subgroup ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ Z))
    {d : ℕ} (ρ : ((𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ Z) →*
      (Matrix (Fin d) (Fin d) k)ˣ) (hρ : Function.Injective ρ) (w : Fin d → ℝ)
    (hdiag : ∀ t ∈ T, ∃ a : Fin d → k, (ρ t : Matrix (Fin d) (Fin d) k) = Matrix.diagonal a)
    (hsep : ∀ i j, w i ≠ w j → ∃ t ∈ T,
      (ρ t : Matrix (Fin d) (Fin d) k) i i ≠ (ρ t : Matrix (Fin d) (Fin d) k) j j)
    (hU : ∀ u ∈ U, ∀ i j, w i ≤ w j →
      (ρ u : Matrix (Fin d) (Fin d) k) i j = (1 : Matrix (Fin d) (Fin d) k) i j)
    (hV : ∀ v ∈ V, ∀ i j, w j ≤ w i →
      (ρ v : Matrix (Fin d) (Fin d) k) i j = (1 : Matrix (Fin d) (Fin d) k) i j)
    (hTU : T ≤ Subgroup.normalizer (U : Set _)) (hTV : T ≤ Subgroup.normalizer (V : Set _))
    (hf : ∀ x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      ∃ b ∈ T ⊔ V, ∃ u ∈ U, x ≫ f = b * u)
    (n : (𝟙_ (Over (Spec (CommRingCat.of k)))) ⟶ Z)
    (hnT : n ∈ Subgroup.normalizer (T : Set _))
    (hnU : n ∈ Subgroup.normalizer (U : Set _)) : n ∈ T := by
  let B := T ⊔ V
  have hB (b) (hb : b ∈ B) : ∃ t ∈ T, ∃ v ∈ V, b = t * v := by
    change b ∈ ((T ⊔ V : Subgroup _) : Set _) at hb
    rw [Subgroup.coe_mul_of_left_le_normalizer_right T V hTV] at hb
    obtain ⟨t, ht, v, hv, he⟩ := hb
    exact ⟨t, ht, v, hv, he.symm⟩
  have heq {x} (hx : (ρ x : Matrix (Fin d) (Fin d) k) = 1) : x = 1 :=
    hρ (Units.ext (by simpa only [map_one, Units.val_one] using hx))
  have hdBU : Disjoint B U := Subgroup.disjoint_def.mpr fun hb hu ↦ by
    obtain ⟨t, ht, v, hv, rfl⟩ := hB _ hb
    obtain ⟨a, ha⟩ := hdiag t ht
    apply heq
    ext i j
    by_cases hij : w i ≤ w j
    · exact hU _ hu _ _ hij
    · have hji := lt_of_not_ge hij
      have hne : i ≠ j := fun he ↦ (ne_of_gt hji) (congrArg w he)
      rw [map_mul, Units.val_mul, ha, Matrix.diagonal_mul,
        hV _ hv _ _ hji.le, Matrix.one_apply_ne hne, mul_zero]
  have hdTV : Disjoint T V := Subgroup.disjoint_def.mpr fun ht hv ↦ by
    obtain ⟨a, ha⟩ := hdiag _ ht
    apply heq
    ext i j
    by_cases he : i = j
    · subst j
      exact hV _ hv _ _ le_rfl
    · rw [ha, Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  have hcU u (hu : u ∈ U) (hc : ∀ t ∈ T, Commute t u) : u = 1 :=
    eq_one_of_commute_of_weight_le ρ hρ w T hdiag hsep (hU u hu) hc
  have hcV v (hv : v ∈ V) (hc : ∀ t ∈ T, Commute t v) : v = 1 :=
    eq_one_of_commute_of_weight_le (O := ℝᵒᵈ) ρ hρ w T hdiag hsep (hV v hv) hc
  exact mem_torus_of_mem_normalizer_of_dominant_product f T B U V le_sup_left hTU hdBU hTV hdTV
    hcU hcV hB hf n hnT hnU

end OppositeProducts

local notation "R" => CommRingCat.of ℝ
local notation "C" => CommRingCat.of ℂ
local notation "SR" => specOver ℝ ℝ
local notation "SC" => specOver ℝ ℂ
local notation "b" => specOverHom ℝ (Algebra.ofId ℝ ℂ)

variable (G : Grp (Over (Spec R))) (P : Subobject G)

local notation "T" => (P : Grp (Over (Spec R)))
local notation "A" => subgroupSchemePoints G P SR
local notation "AC" => subgroupSchemePoints G P SC
local notation "pC" =>
  (show (SR ⟶ G.X) →* (SC ⟶ G.X) from ((yonedaGrpObj G.X).map (Opposite.op b)).hom)
local notation "NR" => Subgroup.normalizer (A : Set (SR ⟶ G.X))
local notation "NC" => Subgroup.normalizer (AC : Set (SC ⟶ G.X))

abbrev normalizerSchemeOver := fun X ↦ @RealGroupPoints.over X
abbrev normalizerSchemeGrpObj := fun X ↦ @RealGroupPoints.groupObject X
attribute [local instance] normalizerSchemeOver normalizerSchemeGrpObj

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by a real normalizer element restricts to the actual closed
split torus scheme.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_torus_restriction_of_mem_realNormalizer [IsAffine G.X.left]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (n : SR ⟶ G.X) (hn : n ∈ NR) :
    ∃ f : T ⟶ T, f.hom.hom ≫ P.arrow.hom.hom =
      P.arrow.hom.hom ≫ conjugationByRealPoint G.X.left n := by
  let i := P.arrow
  let c : G ⟶ G := Grp.homMk (conjugationByRealPoint G.X.left n)
  let : IsClosedImmersion i.hom.hom.left := hP
  obtain ⟨f, hf⟩ := exists_groupHom_factor_of_comp_squareRealPoints T hT i (i ≫ c) (by
    intro t
    have ht : (t ^ 2) ≫ i.hom.hom ∈ A :=
      (mem_subgroupSchemePoints_iff G P SR _).mpr ⟨t ^ 2, rfl⟩
    have h := (Subgroup.mem_normalizer_iff.mp hn _).mp ht
    apply (mem_subgroupSchemePoints_iff G P SR _).mp at h
    rw [Grp.comp_hom_hom, ← Category.assoc]
    change ∃ q : SR ⟶ (T).X, q ≫ i.hom.hom =
      (((t ^ 2) ≫ i.hom.hom) ≫ conjugationByRealPoint G.X.left n)
    rw [realPoint_comp_conjugationByRealPoint]
    exact h)
  exact ⟨f, congrArg (fun h : T ⟶ G ↦ h.hom.hom) hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic conjugation isomorphism of the torus, in particular the
one supplied by a normalized quarter rotation, gives membership in the
original real-point normalizer.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_realNormalizer_of_torus_conjugationIso (n : SR ⟶ G.X) (s : T ≅ T)
    (hs : s.hom.hom.hom ≫ P.arrow.hom.hom =
      P.arrow.hom.hom ≫ conjugationByRealPoint G.X.left n) : n ∈ NR := by
  let i := P.arrow.hom.hom
  have hq (t : SR ⟶ (T).X) : MulAut.conj n (t ≫ i) = (t ≫ s.hom.hom.hom) ≫ i := by
    calc
      _ = (t ≫ i) ≫ conjugationByRealPoint G.X.left n :=
        (realPoint_comp_conjugationByRealPoint G.X.left n (t ≫ i)).symm
      _ = _ := by
        change (t ≫ P.arrow.hom.hom) ≫ conjugationByRealPoint G.X.left n =
          (t ≫ s.hom.hom.hom) ≫ P.arrow.hom.hom
        rw [Category.assoc, ← hs, ← Category.assoc]
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := (mem_subgroupSchemePoints_iff G P SR _).mp hx
    exact (mem_subgroupSchemePoints_iff G P SR _).mpr ⟨t ≫ s.hom.hom.hom, (hq t).symm⟩
  · intro hx
    obtain ⟨t, ht⟩ := (mem_subgroupSchemePoints_iff G P SR _).mp hx
    let u := t ≫ s.inv.hom.hom
    apply (mem_subgroupSchemePoints_iff G P SR _).mpr
    refine ⟨u, (MulAut.conj n).injective ((hq u).trans ?_)⟩
    have h : s.inv.hom.hom ≫ s.hom.hom.hom = 𝟙 (T).X := by
      exact (Grp.comp_hom_hom s.inv s.hom).symm.trans
        (congrArg (fun k : T ⟶ T ↦ k.hom.hom) s.inv_hom_id)
    simpa only [u, Category.assoc, h, Category.id_comp] using
      (show t ≫ i = MulAut.conj n x from ht)

set_option backward.isDefEq.respectTransparency false in
/-- A real point factors through a closed immersion if its scalar extension
to the complex numbers factors through that immersion.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_realPoint_factor_of_complexPoint_factor
    {Y Z : Grp (Over (Spec R))} [IsAffine Z.X.left]
    (i : Y ⟶ Z) [IsClosedImmersion i.hom.hom.left]
    (x : SR ⟶ Z.X) (q : SC ⟶ Y.X) (hq : q ≫ i.hom.hom = b ≫ x) :
    ∃ y : SR ⟶ Y.X, y ≫ i.hom.hom = x := by
  apply (realPoints_mem_range_iff_vanish i.hom.hom x).mpr
  intro a ha
  have heval : (ΓSpecIso C).hom ((b ≫ x).left.appTop a) =
      (realPointsEvaluation Z.X.left x a : ℂ) := by
    change ((Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫ x.left).appTop ≫ (ΓSpecIso C).hom) a =
      (x.left.appTop ≫ (ΓSpecIso R).hom ≫ CommRingCat.ofHom (algebraMap ℝ ℂ)) a
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  have hz : (realPointsEvaluation Z.X.left x a : ℂ) = 0 := by
    rw [← heval, ← hq, Over.comp_left, Scheme.Hom.comp_appTop]
    let ev : Γ(Y.X.left, ⊤) →+* ℂ := (q.left.appTop ≫ (ΓSpecIso C).hom).hom
    change ev (i.hom.hom.left.appTop a) = 0
    exact (congrArg ev ha).trans (map_zero ev)
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_zero] using hz)

set_option backward.isDefEq.respectTransparency false in
/-- A real point belongs to the original closed torus if its complex point
belongs to that torus.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem comap_complexPoints_subgroupSchemePoints [IsAffine G.X.left]
    (hP : IsClosedSubgroupScheme G P) : (AC).comap pC = A := by
  ext x
  constructor
  · intro hx
    change b ≫ x ∈ AC at hx
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G P SC _).mp hx
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    exact (mem_subgroupSchemePoints_iff G P SR _).mpr
      (exists_realPoint_factor_of_complexPoint_factor P.arrow x q hq)
  · intro hx
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G P SR _).mp hx
    exact (mem_subgroupSchemePoints_iff G P SC _).mpr ⟨b ≫ q, by
      change (b ≫ q) ≫ P.arrow.hom.hom = b ≫ x
      rw [Category.assoc, hq]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every real normalizer element maps into the normalizer of the torus
on complex points.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complexPoint_mem_normalizer_of_mem_realNormalizer [IsAffine G.X.left]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T)
    (n : SR ⟶ G.X) (hn : n ∈ NR) : pC n ∈ NC := by
  have hforward (g : SR ⟶ G.X) (hg : g ∈ NR)
      (x : SC ⟶ G.X) (hx : x ∈ AC) : pC g * x * (pC g)⁻¹ ∈ AC := by
    obtain ⟨f, hf⟩ := exists_torus_restriction_of_mem_realNormalizer G P hP hT g hg
    obtain ⟨q, rfl⟩ := (mem_subgroupSchemePoints_iff G P SC _).mp hx
    have hb : realBaseStructureMap SC = b := Over.OverMorphism.ext rfl
    apply (mem_subgroupSchemePoints_iff G P SC _).mpr
    refine ⟨q ≫ f.hom.hom, ?_⟩
    rw [Category.assoc, hf, ← Category.assoc, comp_conjugationByRealPoint, hb]
    rfl
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨hforward n hn x, fun hx ↦ ?_⟩
  have h := hforward n⁻¹ ((NR).inv_mem hn) _ hx
  have he : pC n⁻¹ * (pC n * x * (pC n)⁻¹) * (pC n⁻¹)⁻¹ = x := by
    rw [map_inv]
    group
  exact he ▸ h

set_option maxHeartbeats 1000000 in
/-- Scalar extension maps the original real compact normalizer quotient
into the complex normalizer quotient.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def realNormalizerQuotientToComplex [IsAffine G.X.left]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) (K : Subgroup (SR ⟶ G.X)) :
    (↥(K ⊓ NR) ⧸ (A).subgroupOf (K ⊓ NR)) →*
      (↥(⊤ ⊓ NC) ⧸ (AC).subgroupOf (⊤ ⊓ NC)) :=
  normalizerQuotientMap pC A K AC ⊤
    (fun n hn ↦ ⟨Subgroup.mem_top _,
      complexPoint_mem_normalizer_of_mem_realNormalizer G P hP hT n hn.2⟩)
    (comap_complexPoints_subgroupSchemePoints G P hP).ge

set_option maxHeartbeats 1000000 in
/-- The map of real and complex normalizer quotients is injective because
membership of a real point in the torus descends from the complex points.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem realNormalizerQuotientToComplex_injective [IsAffine G.X.left]
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) (K : Subgroup (SR ⟶ G.X)) :
    Function.Injective (realNormalizerQuotientToComplex G P hP hT K) :=
  normalizerQuotientMap_injective pC A K AC ⊤ _ _
    (comap_complexPoints_subgroupSchemePoints G P hP).le

end Langlands.RealCoveringGroups
