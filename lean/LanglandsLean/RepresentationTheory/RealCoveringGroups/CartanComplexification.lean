import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Unramified.LocalStructure

open Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme TopologicalSpace
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

/-!
# Integrality of the complexification

A smooth geometrically connected affine real algebraic group has an integral
complexification. This is the geometric input for real-point separation in
`unitary_shimura.algebraic_cartan_lie_comparison`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem isReduced_of_smooth_over_field
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    IsReduced A := by
  constructor
  intro a ha
  apply eq_zero_of_localization a
  intro q hq
  let : q.IsPrime := hq.isPrime
  let : Algebra.IsSmoothAt k q := by
    change (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A
    rw [Algebra.smoothLocus_eq_univ]
    trivial
  obtain ⟨b, hb, n, hAlg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := q)
  let _ := hAlg
  let _ := hTower
  let _ := hEtale
  let R := MvPolynomial (Fin n) k
  let S := Localization.Away b
  let K := FractionRing R
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K)
  let : IsReduced (K ⊗[R] S) := Algebra.FormallyUnramified.isReduced_of_field K _
  let : IsReduced S := isReduced_of_injective _ hinj
  have hz : algebraMap A S a = 0 := (ha.map (algebraMap A S)).eq_zero
  let f : S →ₐ[A] Localization.AtPrime q :=
    IsLocalization.Away.liftAlgHom b (f := Algebra.ofId A (Localization.AtPrime q))
      (IsLocalization.map_units (Localization.AtPrime q) (⟨b, hb⟩ : q.primeCompl))
  rw [← f.commutes a, hz, map_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open MonObj MonoidalCategory CartesianMonoidalCategory in
private theorem irreducibleSpace_of_connected_algebraicGroup
    {k : Type*} [Field k] [IsAlgClosed k] {G : Scheme} (f : G ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [GrpObj (Over.mk f)] [NoetherianSpace G] [ConnectedSpace G] :
    IrreducibleSpace G := by
  classical
  have := LocallyOfFiniteType.jacobsonSpace f
  let x₀ : G := Classical.choice (inferInstance : Nonempty G)
  let Z := irreducibleComponent x₀
  have hZ : Z ∈ irreducibleComponents G := irreducibleComponent_mem_irreducibleComponents x₀
  obtain ⟨U, hUo, hUne, hUZ⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  have hUi : IsIrreducible U := ⟨hUne, hZ.1.2.open_subset hUo hUZ⟩
  obtain ⟨x, hxU, hxc⟩ := nonempty_inter_closedPoints hUne hUo.isLocallyClosed
  have hn (y : G) (hyc : y ∈ closedPoints G) :
      ∃ V : Set G, IsOpen V ∧ y ∈ V ∧ IsIrreducible V := by
    let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hxc⟩).2
    let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hyc⟩).2
    let α := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫
      (GrpObj.mulRight (A := Over.mk f) y')
    have hα : x' ≫ α.hom = y' := by
      dsimp only [Iso.trans_hom, Iso.symm_hom, α]
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      simp [comp_lift_assoc]
    have hα' : α.hom.left x = y := by
      simpa [x', y', pointEquivClosedPoint] using congr(($hα).left (IsLocalRing.closedPoint k))
    let h := α.hom.left.homeomorph
    refine ⟨h '' U, h.isOpenMap U hUo, ⟨x, hxU, hα'⟩, hUi.image _ h.continuous.continuousOn⟩
  have hd : (irreducibleComponents G).PairwiseDisjoint id := by
    intro C hC D hD hne
    apply disjoint_iff_inter_eq_empty.mpr
    by_contra hnon
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (Set.nonempty_iff_ne_empty.mpr hnon)
      ((isClosed_of_mem_irreducibleComponents C hC).inter
        (isClosed_of_mem_irreducibleComponents D hD)).isLocallyClosed
    obtain ⟨V, hVo, hyV, hVi⟩ := hn y hyc
    have hCsub : C ⊆ closure V :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hC.1.2 hVo
        ⟨y, hy.1, hyV⟩).trans (closure_mono inter_subset_right)
    have hDsub : D ⊆ closure V :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hD.1.2 hVo
        ⟨y, hy.2, hyV⟩).trans (closure_mono inter_subset_right)
    exact hne ((hCsub.antisymm (hC.2 hVi.closure hCsub)).trans
      (hDsub.antisymm (hD.2 hVi.closure hDsub)).symm)
  let T := ⋃₀ (irreducibleComponents G \ {Z})
  have hTc : IsClosed T := by
    rw [show T = ⋃₀ (irreducibleComponents G \ {Z}) from rfl, sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun V hV ↦ isClosed_of_mem_irreducibleComponents V hV.1
  have hZT : Z = Tᶜ := by
    ext y
    constructor
    · intro hy hyT
      obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp hyT
      exact Set.disjoint_left.mp (hd hZ hV.1 (Ne.symm hV.2)) hy hyV
    · intro hy
      obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp
        (show y ∈ ⋃₀ irreducibleComponents G by rw [sUnion_irreducibleComponents]; trivial)
      by_cases he : V = Z
      · exact he ▸ hyV
      · exact (hy (Set.mem_sUnion.mpr ⟨V, ⟨hV, he⟩, hyV⟩)).elim
  have hZo : IsOpen Z := hZT ▸ hTc.isOpen_compl
  have huniv : Z = univ :=
    (isClopen_iff.mp ⟨isClosed_of_mem_irreducibleComponents Z hZ, hZo⟩)
      |>.resolve_left hZ.1.nonempty.ne_empty
  apply (irreducibleSpace_def G).mpr
  change IsIrreducible (univ : Set G)
  rw [← huniv]
  exact hZ.1


local notation "R" => CommRingCat.of ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The scalar extension of a smooth geometrically connected affine real
group to an algebraically closed field is irreducible.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem irreducibleSpace_scalarExtension_of_geometricallyConnected
    (k : Type) [Field k] [Algebra ℝ k] [IsAlgClosed k]
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] :
    IrreducibleSpace ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ k)))).obj G.X).left := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
  let X := ((Over.pullback b).mapGrp.obj G).X
  let f := pullback.snd G.X.hom b
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
  let : IsAffine (pullback G.X.hom b) := inferInstance
  let : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom b))
  let : IsNoetherian (pullback G.X.hom b) := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  let : ConnectedSpace ↥(pullback G.X.hom b) :=
    GeometricallyConnected.connectedSpace_of_subsingleton f
  let : GrpObj (Over.mk f) := (show GrpObj X from inferInstance)
  change IrreducibleSpace ↥(pullback G.X.hom b)
  exact irreducibleSpace_of_connected_algebraicGroup (pullback.snd G.X.hom b)

set_option backward.isDefEq.respectTransparency false in
/-- The complexification of a smooth geometrically connected affine real
group is irreducible.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem irreducibleSpace_complexification_of_geometricallyConnected
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] :
    IrreducibleSpace ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).obj G.X).left :=
  irreducibleSpace_scalarExtension_of_geometricallyConnected ℂ G

set_option backward.isDefEq.respectTransparency false in
/-- The complexification of a smooth geometrically connected affine real algebraic group
has an integral coordinate algebra. -/
theorem isDomain_complexification_of_geometricallyConnected
    (G : Scheme) [G.Over (Spec R)] [IsAffine G] [GrpObj (G.asOver (Spec R))]
    [Smooth (G ↘ Spec R)] [GeometricallyConnected (G ↘ Spec R)] :
    let : Algebra ℝ Γ(G, ⊤) := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
    IsDomain (ℂ ⊗[ℝ] Γ(G, ⊤)) := by
  let A := (Γ(G, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  let B := ℂ ⊗[ℝ] A
  let f := G ↘ Spec R
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  let f' := Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
  have h : G.isoSpec.inv ≫ f = f' := by
    change G.isoSpec.inv ≫ (G ↘ Spec R) = Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let j := pullback.map f g f' g G.isoSpec.hom (𝟙 _) (𝟙 _)
    (by rw [← h, Iso.hom_inv_id_assoc, Category.comp_id]) (by simp)
  let e : pullback f g ≅ Spec (.of B) :=
    asIso j ≪≫ pullbackSymmetry f' g ≪≫ pullbackSpecIso ℝ ℂ A
  let H := Grp.mk (G.asOver (Spec R))
  let : IsAffine H.X.left := inferInstanceAs (IsAffine G)
  let : Smooth H.X.hom := inferInstanceAs (Smooth (G ↘ Spec R))
  let : GeometricallyConnected H.X.hom := inferInstanceAs (GeometricallyConnected (G ↘ Spec R))
  have hirr : IrreducibleSpace ↥(pullback f g) :=
    irreducibleSpace_complexification_of_geometricallyConnected H
  let : IrreducibleSpace ↥(Spec (.of B)) := e.hom.homeomorph.irreducibleSpace_iff.mp hirr
  let : Algebra.Smooth ℝ A := smooth_coordinateAlgebra G
  let : _root_.IsReduced B := isReduced_of_smooth_over_field ℂ B
  exact (affine_isIntegral_iff (.of B)).mp (isIntegral_of_irreducibleSpace_of_isReduced _)

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth geometrically connected affine real group, a morphism
whose real image contains a nonempty open set remains dominant after
extension of scalars to any field.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem isDominant_scalarExtension_of_open_realPoints_range
    (k : Type) [Field k] [Algebra ℝ k]
    (G : Scheme) [G.Over (Spec R)] [IsAffine G] [GrpObj (G.asOver (Spec R))]
    [Smooth (G ↘ Spec R)] [GeometricallyConnected (G ↘ Spec R)]
    {X : Over (Spec R)} [IsAffine X.left] (f : X ⟶ G.asOver (Spec R))
    {U : Set (points ℝ G ℝ)} (hU : @IsOpen _ (realPointsTopology G) U) (hne : U.Nonempty)
    (hf : ∀ p ∈ U, ∃ q : specOver ℝ ℝ ⟶ X, q ≫ f = p) :
    IsDominant (((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap ℝ k)))).map f).left) := by
  let A := (Γ(G, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra R (G.asOver (Spec R))
  let : IsDomain (ℂ ⊗[ℝ] A) := isDomain_complexification_of_geometricallyConnected G
  let : IsDomain A := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A)
    (Algebra.TensorProduct.includeRight_injective Complex.ofReal_injective)
  let : _root_.IsReduced Γ(G, ⊤) := inferInstanceAs (_root_.IsReduced A)
  let : IsReduced G := isReduced_of_isAffine_isReduced G
  let Y := G.asOver (Spec R)
  let : IsAffine Y.left := inferInstanceAs (IsAffine G)
  let : IsReduced Y.left := inferInstanceAs (IsReduced G)
  let : IsDominant f.left := isDominant_of_open_realPoints_range G f hU hne hf
  let : IsSchemeTheoreticallyDominant f.left := IsSchemeTheoreticallyDominant.of_isDominant f.left
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ k))
  let : Flat b := by dsimp only [b]; infer_instance
  let φ := ((Over.pullback b).map f).left
  have hs : φ ≫ pullback.snd Y.hom b = pullback.snd X.hom b := by
    simp [φ, Y, Over.pullback_map_left]
  have hφ : φ ≫ pullback.fst Y.hom b = pullback.fst X.hom b ≫ f.left := by
    simp [φ, Y, Over.pullback_map_left]
  have h := IsPullback.of_right (h₁₁ := φ) (h₂₁ := f.left) (by
    rw [hs, Over.w f]
    exact (IsPullback.of_hasPullback X.hom b).flip) hφ
      (IsPullback.of_hasPullback Y.hom b).flip
  let : IsSchemeTheoreticallyDominant φ := IsSchemeTheoreticallyDominant.of_isPullback h.flip
  let : IsAffineHom X.hom := isAffineHom_of_isAffine X.hom
  let : IsAffineHom Y.hom := isAffineHom_of_isAffine Y.hom
  let : IsAffine ((Over.pullback b).obj X).left :=
    inferInstanceAs (IsAffine (pullback X.hom b))
  let : IsAffine ((Over.pullback b).obj (G.asOver (Spec R))).left :=
    inferInstanceAs (IsAffine (pullback Y.hom b))
  let : IsAffineHom φ := isAffineHom_of_isAffine φ
  change IsDominant φ
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- For a smooth geometrically connected affine real group, a morphism
whose real image contains a nonempty open set remains dominant after
extension of scalars to the complex numbers.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem isDominant_complexification_of_open_realPoints_range
    (G : Scheme) [G.Over (Spec R)] [IsAffine G] [GrpObj (G.asOver (Spec R))]
    [Smooth (G ↘ Spec R)] [GeometricallyConnected (G ↘ Spec R)]
    {X : Over (Spec R)} [IsAffine X.left] (f : X ⟶ G.asOver (Spec R))
    {U : Set (points ℝ G ℝ)} (hU : @IsOpen _ (realPointsTopology G) U) (hne : U.Nonempty)
    (hf : ∀ p ∈ U, ∃ q : specOver ℝ ℝ ⟶ X, q ≫ f = p) :
    IsDominant (((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap ℝ ℂ)))).map f).left) :=
  isDominant_scalarExtension_of_open_realPoints_range ℂ G f hU hne hf

end Langlands.RealCoveringGroups
