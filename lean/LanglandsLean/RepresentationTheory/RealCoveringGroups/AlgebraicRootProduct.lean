import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AlgebraicCartanWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # The ordered product of root curves and the split torus -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Filter
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "RootLine" => specOver ℝ (Polynomial ℝ)
local notation "RootParameters" idx:arg => specOver ℝ (MvPolynomial idx ℝ)

variable {κ : Type} {T G : Grp (Over (Spec R))}

/-- Multiply the negative root curves in the specified order, then the torus
element, then the positive root curves in the specified order.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
def orderedRootProduct (j : T ⟶ G) (u : κ → (RootLine ⟶ G.X)) (neg pos : List κ) :
    RootParameters κ ⊗ T.X ⟶ G.X :=
  let root (i : κ) := fst (RootParameters κ) T.X ≫ specOverHom ℝ (Polynomial.aeval (MvPolynomial.X i)) ≫ u i
  (neg.map root).prod * (snd (RootParameters κ) T.X ≫ j.hom.hom) * (pos.map root).prod

set_option backward.isDefEq.respectTransparency false in
private theorem affineSpace_coordinate_eval {B : Type} [CommRing B] [Algebra ℝ B]
    (x : κ → B) (i : κ) :
    specOverHom ℝ (MvPolynomial.aeval x) ≫
      specOverHom ℝ (Polynomial.aeval (MvPolynomial.X i)) =
        specOverHom ℝ (Polynomial.aeval (x i)) := by
  let a : MvPolynomial κ ℝ →ₐ[ℝ] B := MvPolynomial.aeval x
  let b : Polynomial ℝ →ₐ[ℝ] MvPolynomial κ ℝ := Polynomial.aeval (MvPolynomial.X i)
  let c : Polynomial ℝ →ₐ[ℝ] B := Polynomial.aeval (x i)
  have h : a.comp b = c := by
    apply Polynomial.algHom_ext
    simp only [a, b, c, AlgHom.comp_apply, Polynomial.aeval_X, MvPolynomial.aeval_X]
  apply Over.OverMorphism.ext
  change CategoryStruct.comp (Spec.map (CommRingCat.ofHom a.toRingHom))
    (Spec.map (CommRingCat.ofHom b.toRingHom)) = Spec.map (CommRingCat.ofHom c.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun e : Polynomial ℝ →ₐ[ℝ] B ↦ Spec.map (CommRingCat.ofHom e.toRingHom)) h

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the ordered product at a tuple of root parameters and a
torus point is the ordered product of the evaluated factors.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem orderedRootProduct_eval (j : T ⟶ G) (u : κ → (RootLine ⟶ G.X)) (neg pos : List κ)
    {B : Type} [CommRing B] [Algebra ℝ B] (x : κ → B) (t : specOver ℝ B ⟶ T.X) :
    lift (specOverHom ℝ (MvPolynomial.aeval x)) t ≫ orderedRootProduct j u neg pos =
      (neg.map fun i ↦ specOverHom ℝ (Polynomial.aeval (x i)) ≫ u i).prod *
        (t ≫ j.hom.hom) * (pos.map fun i ↦ specOverHom ℝ (Polynomial.aeval (x i)) ≫ u i).prod := by
  let q := lift (specOverHom ℝ (MvPolynomial.aeval x)) t
  let p : (RootParameters κ ⊗ T.X ⟶ G.X) →* (specOver ℝ B ⟶ G.X) :=
    ((yonedaGrpObj G.X).map (op q)).hom
  let v (i : κ) := fst (RootParameters κ) T.X ≫ specOverHom ℝ (Polynomial.aeval (MvPolynomial.X i)) ≫ u i
  have hv (i : κ) : p (v i) = specOverHom ℝ (Polynomial.aeval (x i)) ≫ u i := by
    change q ≫ fst (RootParameters κ) T.X ≫ specOverHom ℝ (Polynomial.aeval (MvPolynomial.X i)) ≫ u i = _
    rw [← Category.assoc, ← Category.assoc, lift_fst, affineSpace_coordinate_eval]
  have ht : p (snd (RootParameters κ) T.X ≫ j.hom.hom) = t ≫ j.hom.hom := by
    change q ≫ snd (RootParameters κ) T.X ≫ j.hom.hom = _
    rw [← Category.assoc, lift_snd]
  change p ((neg.map v).prod * (snd (RootParameters κ) T.X ≫ j.hom.hom) * (pos.map v).prod) = _
  simp only [map_mul, ht, map_list_prod, List.map_map, Function.comp_def, hv]

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the source over a commutative real algebra has a tuple
of root parameters and a torus point. -/
theorem exists_orderedRootProduct_parameters
    {B : Type} [CommRing B] [Algebra ℝ B] (p : specOver ℝ B ⟶ RootParameters κ ⊗ T.X) :
    ∃ x : κ → B, ∃ t : specOver ℝ B ⟶ T.X, p = lift (specOverHom ℝ (MvPolynomial.aeval x)) t := by
  let F := AlgebraicGeometry.algSpec R
  let ff : F.FullyFaithful := AlgebraicGeometry.algSpec.fullyFaithful
  let q : F.obj (op (CommAlgCat.of R B)) ⟶ F.obj (op (CommAlgCat.of R (MvPolynomial κ ℝ))) :=
    p ≫ fst (RootParameters κ) T.X
  let f : op (CommAlgCat.of R B) ⟶ op (CommAlgCat.of R (MvPolynomial κ ℝ)) := ff.preimage q
  let g : MvPolynomial κ ℝ →ₐ[ℝ] B := f.unop.hom
  let x : κ → B := fun i ↦ g (MvPolynomial.X i)
  have hg : MvPolynomial.aeval x = g := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ _
  have hF : specOverHom ℝ g = F.map f := Over.OverMorphism.ext rfl
  refine ⟨x, p ≫ snd (RootParameters κ) T.X, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, hg, hF]
    exact (ff.map_preimage q).symm
  · rw [lift_snd]

section RootSpan

open LieAlgebra LieModule

/-- A nonzero vector in each nonzero root space, together with the splitting
Cartan subalgebra, spans the ambient reductive Lie algebra. -/
theorem sup_span_root_vectors_eq_top
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [HasCentralRadical ℝ D] (a : LieSubalgebra ℝ D)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (e : a.root → D) (he₀ : ∀ α, e α ≠ 0)
    (he : ∀ α, e α ∈ rootSpace a (α.1 : a → ℝ)) :
    a.toSubmodule ⊔ Submodule.span ℝ (Set.range e) = ⊤ := by
  apply top_unique
  rw [← LieSubmodule.top_toSubmodule (L := a), ← iSup_genWeightSpace_eq_top' ℝ a D,
    LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α x hx ↦ ?_
  change x ∈ rootSpace a (α : a → ℝ) at hx
  by_cases hα : (α : a → ℝ) = 0
  · rw [hα, rootSpace_zero_eq] at hx
    exact (le_sup_left : a.toSubmodule ≤ a.toSubmodule ⊔ Submodule.span ℝ (Set.range e)) hx
  · let r : a.root := ⟨α, by simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using (show α.IsNonZero from hα)⟩
    let v : rootSpace a (α : a → ℝ) := ⟨e r, he r⟩
    have hv : v ≠ 0 := fun h ↦ he₀ r (congrArg Subtype.val h)
    have hdim := (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical
      a (α : a → ℝ) hα α.genWeightSpace_ne_bot).1
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim ⟨x, hx⟩
    have hx' : c • e r = x := congrArg Subtype.val hc
    rw [← hx']
    exact (le_sup_right : Submodule.span ℝ (Set.range e) ≤
      a.toSubmodule ⊔ Submodule.span ℝ (Set.range e))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))

end RootSpan

section Source

open CategoryTheory.Limits Langlands.Tori

set_option backward.isDefEq.respectTransparency false in
private theorem irreducibleSpace_of_splitTorus {k : Type} [Field k]
    {Q : Grp (Over (Spec (.of k)))} (hQ : IsSplitTorus k Q) :
    IrreducibleSpace Q.X.left := by
  obtain ⟨M, hM, ⟨e⟩⟩ := hQ
  let : Module.Free ℤ M := hM
  let : IsAddTorsionFree M := IsAddTorsionFree.of_isTorsionFree ℤ M
  have hm : (inferInstance : Module ℤ M) = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  let : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.mp
    (Module.Finite.iff_addGroup_fg.mp (hm ▸ (inferInstance : Module.Finite ℤ M)))
  let f := ((Grp.forget (Over (Spec (.of k))) ⋙ Over.forget (Spec (.of k))).mapIso e).hom
  exact f.homeomorph.irreducibleSpace_iff.mpr
    (inferInstanceAs (IrreducibleSpace ↥(Spec (.of (AddMonoidAlgebra k M)))))

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

set_option backward.isDefEq.respectTransparency false in
/-- The source of the ordered product is locally of finite type after
scalar extension and irreducible when the complexified torus is split.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem complex_rootProductSource_finiteType_irreducible [Finite κ]
    (hT : IsSplitTorus ℝ T)
    (hTC : IsSplitTorus ℂ ((Over.pullback b).mapGrp.obj T)) :
    LocallyOfFiniteType ((Over.pullback b).obj (RootParameters κ ⊗ T.X)).hom ∧
      IrreducibleSpace ((Over.pullback b).obj (RootParameters κ ⊗ T.X)).left := by
  let p : Spec (.of (MvPolynomial κ ℝ)) ⟶ Spec R := (RootParameters κ).hom
  let q := T.X.hom
  have hp : (AffineSpace.SpecIso κ R).inv ≫ (AffineSpace κ (Spec R) ↘ Spec R) = p :=
    AffineSpace.SpecIso_inv_over (n := κ) R
  let : LocallyOfFinitePresentation p := by
    rw [← hp, MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFinitePresentation)]
    infer_instance
  let : Smooth q := hT.smooth
  have hfin : LocallyOfFiniteType ((Over.pullback b).obj (RootParameters κ ⊗ T.X)).hom := by
    change LocallyOfFiniteType (pullback.snd (pullback.fst p q ≫ p) b)
    infer_instance
  let : GeometricallyIrreducible p := by
    rw [← hp, MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible)]
    infer_instance
  let : Flat p := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap ℝ (MvPolynomial κ ℝ))))
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  let : IrreducibleSpace ↥(pullback q b) := irreducibleSpace_of_splitTorus hTC
  have h : pullback.fst p q ≫ p = pullback.snd p q ≫ q := pullback.condition
  have e : pullback (pullback.snd p q ≫ q) b ≅ pullback p (pullback.fst q b ≫ q) :=
    (pullbackRightPullbackFstIso q b (pullback.snd p q)).symm ≪≫
      pullbackLeftPullbackSndIso p q (pullback.fst q b)
  refine ⟨hfin, ?_⟩
  change IrreducibleSpace ↥(pullback (pullback.fst p q ≫ p) b)
  rw [h]
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance

end Source

section Dominance

open CategoryTheory.Limits

local notation "S" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Grp.X Q).left) → ℝ)

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  RealGroupPoints.smoothHom originalCompactComponentsCharted originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra

local notation "𝔱" => GroupLieAlgebra (Chart T) (S ⟶ T.X)
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
variable [IsAffine T.X.left] [IsAffine G.X.left]
  [Smooth (T.X.left ↘ Spec R)] [Smooth (G.X.left ↘ Spec R)]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordered product is dominant over the complex numbers when the
real torus tangent image and the derivatives of the root curves span the
ambient Lie algebra.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem isDominant_complexification_orderedRootProduct [Fintype κ]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (j : T ⟶ G) (u : κ → (RootLine ⟶ G.X)) (neg pos : List κ)
    (hl : (neg ++ pos).Nodup) (hlmem : ∀ i, i ∈ neg ++ pos)
    (e : κ → 𝔤)
    (hu : ∀ (i : κ) (t : ℝ), specOverHom ℝ (Polynomial.aeval t) ≫ u i =
      lieGroupExp (I := Chart G) (t • e i))
    (hspan : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      (realGroupHom j)).toLinearMap.range ⊔ Submodule.span ℝ (Set.range e) = ⊤) :
    IsDominant (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).map
      (orderedRootProduct j u neg pos)).left) := by
  classical
  let f := orderedRootProduct j u neg pos
  let J := realGroupHom j
  let dj := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J
  have hJ : ContMDiff (Chart T) (Chart G) ∞ J := realGroupHom_smooth j
  let τ := Module.Free.ChooseBasisIndex ℝ 𝔱
  let basis : Module.Basis τ ℝ 𝔱 := Module.Free.chooseBasis ℝ 𝔱
  let : Fintype τ := Fintype.ofFinite τ
  let tList := (Finset.univ : Finset τ).toList
  let l : List (κ ⊕ τ) := (neg.map Sum.inl ++ tList.map Sum.inr) ++ pos.map Sum.inl
  let torusCurve (i : τ) (t : ℝ) : S ⟶ T.X := lieGroupExp (I := Chart T) (t • basis i)
  let curve (i : κ ⊕ τ) (t : ℝ) : S ⟶ G.X :=
    i.elim (fun a ↦ lieGroupExp (I := Chart G) (t • e a)) (fun b ↦ J (torusCurve b t))
  have hcurve (i : κ ⊕ τ) : ContMDiff 𝓘(ℝ, ℝ) (Chart G) ∞ (curve i) := by
    cases i with
    | inl i => exact contMDiff_lieGroupExp_smul (e i)
    | inr i => exact hJ.comp (contMDiff_lieGroupExp_smul (basis i))
  have hcurve₀ (i : κ ⊕ τ) : curve i 0 = 1 := by
    cases i <;> simp [curve, torusCurve, lieGroupExp_zero]
  have hcurvel (i : κ) : rootCompactGenerator (I := Chart G) (curve (.inl i)) (hcurve₀ _) = e i := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact mfderiv_lieGroupExp_smul_zero (e i)
  have hcurver (i : τ) : rootCompactGenerator (I := Chart G) (curve (.inr i)) (hcurve₀ _) =
      dj (basis i) := by
    rw [rootCompactGenerator_eq_mfderiv]
    have htorusCurve := contMDiff_lieGroupExp_smul (I := Chart T) (basis i)
    have htorusCurve₀ : torusCurve i 0 = 1 := by simp [torusCurve, lieGroupExp_zero]
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) (hJ.mdifferentiableAt (by simp))
      (htorusCurve.mdifferentiableAt (by simp)) htorusCurve₀ (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) (Chart G) (curve (.inr i)) 0 (1 : ℝ) =
      dj (mfderiv 𝓘(ℝ, ℝ) (Chart T) (torusCurve i) 0 (1 : ℝ)) at h
    exact h.trans (congrArg dj (mfderiv_lieGroupExp_smul_zero (basis i)))
  let U := Submodule.span ℝ (Set.range fun i ↦ rootCompactGenerator (I := Chart G) (curve i) (hcurve₀ i))
  have htor : Submodule.span ℝ (Set.range fun i ↦ dj (basis i)) = dj.toLinearMap.range := by
    change Submodule.span ℝ (Set.range (dj.toLinearMap ∘ basis)) = _
    rw [Set.range_comp, ← Submodule.map_span, basis.span_eq, LinearMap.range_eq_map]
  have hU : U = ⊤ := by
    apply top_unique
    rw [← hspan, ← htor]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨.inr i, hcurver i⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨.inl i, hcurvel i⟩
  have hdis : List.Disjoint ((neg ++ pos).map (Sum.inl : κ → κ ⊕ τ)) (tList.map Sum.inr) := by
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hz'
    cases hk
  have hnodup : ((neg ++ pos).map (Sum.inl : κ → κ ⊕ τ) ++ tList.map Sum.inr).Nodup :=
    (List.nodup_append').mpr ⟨hl.map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective, hdis⟩
  have hp : l.Perm (((neg ++ pos).map (Sum.inl : κ → κ ⊕ τ)) ++ tList.map Sum.inr) := by
    simp only [l, List.map_append, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hmem (i : κ ⊕ τ) : i ∈ l := by
    cases i with
    | inl i =>
      rcases List.mem_append.mp (hlmem i) with h | h <;> simp [l, h]
    | inr i => simp [l, tList]
  obtain ⟨W, hW, hopen, h1⟩ := mem_nhds_iff.mp
    (range_list_prod_curves_mem_nhds_of_span_eq_top curve hcurve hcurve₀ l (hp.nodup_iff.mpr hnodup)
      hmem hU)
  let : IsAffine (RootParameters κ).left := inferInstanceAs (IsAffine (Spec (.of (MvPolynomial κ ℝ))))
  let : IsAffineHom (RootParameters κ).hom := isAffineHom_of_isAffine _
  let : IsAffine (RootParameters κ ⊗ T.X).left := by rw [Over.tensorObj_left]; infer_instance
  let : GeometricallyConnected (G.X.left ↘ Spec R) := inferInstance
  change IsDominant (((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).map f).left)
  apply isDominant_complexification_of_open_realPoints_range G.X.left f hopen ⟨1, h1⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hW hy
  let t := (tList.map fun i ↦ torusCurve i (x (.inr i))).prod
  refine ⟨lift (specOverHom ℝ (MvPolynomial.aeval fun i ↦ x (.inl i))) t, ?_⟩
  change lift _ t ≫ orderedRootProduct j u neg pos = _
  rw [orderedRootProduct_eval]
  change _ * J t * _ = _
  simp only [hu, l, t, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    map_list_prod, curve, Sum.elim_inl, Sum.elim_inr]

end Dominance

end Langlands.RealCoveringGroups
