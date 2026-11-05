import Mathlib.Analysis.Matrix.Normed
import TauCeti.Geometry.Lie.AutomaticSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFaithfulRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus
import LanglandsLean.AlgebraicGroups.ReductiveGroups.ComplexSubgroupClosure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieIdealExponentialSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure

/-! # Simplicity of the real Lie algebra of a geometrically almost-simple group -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite LieAlgebra
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RealCoveringGroups
open Langlands.ReductiveGroups.ComplexSubgroupClosure
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct MonoidalCategory Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "RR" => CommRingCat.of ℝ
local notation "CC" => CommRingCat.of ℂ
local notation "SR" => specOver ℝ ℝ
local notation "bRC" => Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
local notation "GC[" Q "]" => ((Over.pullback bRC).mapGrp.obj Q)
local notation "Model" Q:arg => Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (SR ⟶ Grp.X Q)

local instance realClosureAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance
local instance realClosureOver (Q : Grp (Over (Spec RR))) : Q.X.left.Over (Spec RR) :=
  ⟨Q.X.hom⟩
local instance realClosureGrp (Q : Grp (Over (Spec RR))) :
    GrpObj (Q.X.left.asOver (Spec RR)) := Q.grp
local instance realClosureSmooth (Q : Grp (Over (Spec RR))) [h : Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ Spec RR) := h
local instance realClosureTopology (Q : Grp (Over (Spec RR))) :
    TopologicalSpace (SR ⟶ Q.X) := realPointsTopology Q.X.left
local instance realClosureCharted (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left]
    [Smooth Q.X.hom] : ChartedSpace (Model Q) (SR ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left
local instance realClosureLie (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left]
    [Smooth Q.X.hom] : LieGroup (Chart Q) ∞ (SR ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance realClosureT2 (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left] :
    T2Space (SR ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance realClosureMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance realClosureFinite (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left]
    [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))

set_option backward.isDefEq.respectTransparency false in
private theorem value_of_realPointComplexificationHom
    (G : Grp (Over (Spec RR))) (p : SR ⟶ G.X) :
    pointValue (GC[G]) (realPointComplexificationHom G p) =
      complexifiedRealPointValue G.X p := by
  change (complexPointMulEquiv G (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p)).left
      (IsLocalRing.closedPoint ℂ) = _
  rw [complexPointMulEquiv_left_eq_pointOfComplexification]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem complexification_isReduced
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec RR)] : IsReduced (GC[G]).X.left := by
  let A := (Γ(G.X.left, ⊤) : Type)
  let : Algebra ℝ A := AlgHomPointsPresheaf.gammaAlgebra RR G.X
  let : IsDomain (ℂ ⊗[ℝ] A) := isDomain_complexification_of_geometricallyConnected G.X.left
  let : IsReduced (Spec (.of (ℂ ⊗[ℝ] A))) := (affine_isReduced_iff _).mpr inferInstance
  let f := G.X.hom
  let f' := Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
  have h : G.X.left.isoSpec.inv ≫ f = f' := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let k := pullback.map f bRC f' bRC G.X.left.isoSpec.hom (𝟙 _) (𝟙 _)
    (by rw [← h, Iso.hom_inv_id_assoc, Category.comp_id]) (by simp)
  let e : pullback f bRC ≅ Spec (.of (ℂ ⊗[ℝ] A)) :=
    asIso k ≪≫ pullbackSymmetry f' bRC ≪≫ pullbackSpecIso ℝ ℂ A
  exact isReduced_of_isOpenImmersion e.hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- Geometric almost-simplicity implies simplicity of the actual real-point
Lie algebra, whose radical is assumed central. -/
theorem isSimple_realLie_of_geometricallyAlmostSimple
    (G : Grp (Over (Spec RR))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec RR)]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    [HasCentralRadical ℝ (Tangent G)] : IsSimple ℝ (Tangent G) := by
  classical
  let Rpts := SR ⟶ G.X
  let Gc := GC[G]
  let L := realPointComplexificationHom G
  have hL : Function.Injective L := realPointComplexificationHom_injective G
  let V := Tangent G
  let : IsTopologicalGroup Rpts := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : IsAlgebraicGroup G.X.left (Spec RR) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  obtain ⟨d, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let f' : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ d := f
  let : IsClosedImmersion f'.hom.hom.left := hf
  let A := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let ρ : Rpts →* Aˣ := generalLinearRealPointHom G.X.left d f'
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left d f')
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left d f'
  have hGc : IsAlmostSimpleAlgebraicGroup Gc := hG
  let : IsAffineHom Gc.X.hom := hGc.1.1.2.1
  let : IsAffine Gc.X.left := isAffine_of_isAffineHom Gc.X.hom
  let : IsReduced Gc.X.left := complexification_isReduced G
  let : LocallyOfFiniteType Gc.X.hom := hGc.1.1.2.2.1
  let A₀ := (Γ(G.X.left, ⊤) : Type)
  let : Algebra ℝ A₀ := AlgHomPointsPresheaf.gammaAlgebra RR G.X
  let : IsDomain (ℂ ⊗[ℝ] A₀) := isDomain_complexification_of_geometricallyConnected G.X.left
  let : IsDomain A₀ := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℝ] ℂ ⊗[ℝ] A₀)
    (Algebra.TensorProduct.includeRight_injective Complex.ofReal_injective)
  let value (g : Rpts) := pointValue Gc (L g)
  have hval (g : Rpts) :
      value g = complexifiedRealPointValue G.X g :=
    value_of_realPointComplexificationHom G g
  have hcont : Continuous value := by
    have h := continuous_complexifiedRealPointValue
      G.X (fun p : Rpts ↦ p) fun a ↦ continuous_realPointsEvaluation G.X.left a
    exact (funext hval).symm ▸ h
  have hdense {U : Set Rpts} (hU : IsOpen U) (hne : U.Nonempty) :
      Dense (value '' U) := by
    have h := denseRange_complexifiedRealPointValue
      G.X (fun p : U ↦ (p : Rpts)) (fun a ha ↦ regular_eq_zero_of_vanish_on_open G.X.left
        hU hne a (fun p hp ↦ ha ⟨p, hp⟩))
    change Dense (Set.range (fun p : U ↦
      complexifiedRealPointValue G.X (p : Rpts))) at h
    simp_rw [← hval] at h
    simpa only [Set.image_eq_range] using h
  have hnotAbelian : ¬ IsLieAbelian V := by
    intro hab
    let S := exponentialSubgroup (G := Rpts) (M := Chart G) (⊤ : Submodule ℝ V)
    let H := S.map L
    have hcentral : S ≤ Subgroup.centralizer (S : Set Rpts) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨X, _, rfl⟩
      change lieGroupExp (I := Chart G) X ∈ Subgroup.centralizer
        (↑(Subgroup.closure ((lieGroupExp (I := Chart G) (G := Rpts)) '' ((⊤ : Submodule ℝ V) : Set V))) : Set Rpts)
      rw [Subgroup.centralizer_closure]
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨Y, _, rfl⟩
      exact (commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi Y X (hab.trivial Y X)).eq
    obtain ⟨e, h0, h1, hExp⟩ := exists_lieGroupExp_localHomeomorph
      (I := Chart G) (G := Rpts)
    have hmem (g : Rpts) (hg : g ∈ e.target) : g ∈ S := by
      have he := (hExp (e.map_target hg)).trans (e.right_inv hg)
      exact Subgroup.subset_closure ⟨e.symm g, Submodule.mem_top, he⟩
    have hd : Dense (pointValue Gc '' (H : Set _)) :=
      (hdense e.open_target ⟨1, h1 ▸ e.map_source h0⟩).mono (by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨L g, ⟨g, hmem g hg, rfl⟩, rfl⟩)
    exact hGc.2.1 (isCommMonObj_of_dense_abelian_complexPoints Gc H hd (by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
      exact Commute.map (show Commute g k from Subgroup.mem_centralizer_iff.mp (hcentral hk) g hg) L))
  by_contra hNS
  obtain ⟨I, J, hI, hsum, hIJ, hJ⟩ := exists_commuting_spanning_ideals_of_not_simple
    (radical_eq_center (R := ℝ) (L := V)) hnotAbelian hNS
  let S := exponentialSubgroup (G := Rpts) (M := Chart G) I.toSubmodule
  let H := S.map L
  obtain ⟨U, hU, h1, hnorm⟩ := exists_open_identity_subset_normalizer ρ hρ hρi
    I.toSubmodule J.toSubmodule (by
      change (I ⊔ J).toSubmodule = ⊤
      rw [hsum]
      rfl) hIJ
  let N := Subgroup.normalizer (H : Set (𝟙_ (Over (Spec CC)) ⟶ Gc.X))
  have hd : Dense (pointValue Gc '' (↑N : Set (𝟙_ (Over (Spec CC)) ⟶ Gc.X))) :=
    (hdense hU ⟨1, h1⟩).mono (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨L g, Subgroup.le_normalizer_map (H := S) L ⟨g, hnorm g hg, rfl⟩, rfl⟩)
  have hconn : _root_.IsConnected (subgroupPointClosure Gc H : Set Gc.X.left) := by
    have hS := (isPathConnected_exponentialSubgroup
      (G := Rpts) (M := Chart G) I.toSubmodule).isConnected
    have hH : _root_.IsConnected (pointValue Gc '' (H : Set _)) := by
      change _root_.IsConnected (pointValue Gc '' (L '' (S : Set Rpts)))
      rw [Set.image_image]
      exact hS.image value hcont.continuousOn
    exact hH.closure
  have hne : ∃ x ∈ H, x ≠ 1 := by
    obtain ⟨X, hXI, hX⟩ : ∃ X ∈ I, X ≠ 0 := by
      by_contra! h
      exact hI (le_antisymm (fun X hXI ↦ (LieSubmodule.mem_bot X).mpr (h X hXI)) bot_le)
    obtain ⟨t, ht⟩ := exists_exp_smul_ne_one_of_ne_zero (I := Chart G) X hX
    let x := lieGroupExp (I := Chart G) (t • X)
    have hx : x ∈ S := Subgroup.subset_closure ⟨t • X, I.smul_mem t hXI, rfl⟩
    exact ⟨L x, ⟨x, hx, rfl⟩, fun h ↦ ht (hL (h.trans L.map_one.symm))⟩
  obtain ⟨Y, hY, Z, hZ, hbr⟩ : ∃ Y ∈ J, ∃ Z ∈ J, ⁅Y, Z⁆ ≠ 0 := by
    by_contra! h
    exact hJ ⟨fun y z ↦ Subtype.ext (h y y.property z z.property)⟩
  obtain ⟨s, t, hst⟩ := exists_exp_smul_not_commute_of_lie_ne_zero ρ hρ hρi Y Z hbr
  let g := lieGroupExp (I := Chart G) (s • Y)
  let k := lieGroupExp (I := Chart G) (t • Z)
  have hgc : g ∈ Subgroup.centralizer (S : Set Rpts) := by
    change g ∈ Subgroup.centralizer
      (↑(Subgroup.closure ((lieGroupExp (I := Chart G) (G := Rpts)) '' (I.toSubmodule : Set V))) : Set Rpts)
    rw [Subgroup.centralizer_closure]
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨X, hX, rfl⟩
    exact (commute_lieGroupExp_of_lie_eq_zero_of_faithful ρ hρ hρi X (s • Y)
      (hIJ X hX (s • Y) (J.smul_mem s hY))).eq
  have hproper : (subgroupPointClosure Gc H : Set Gc.X.left) ≠ Set.univ := by
    apply subgroupPointClosure_ne_univ_of_commuting Gc H (L g) (L k)
    · intro h
      apply hst
      change g * k = k * g
      apply hL
      rw [map_mul, map_mul]
      exact h.eq
    · rintro _ ⟨x, hx, rfl⟩
      exact Commute.map (show Commute x g from Subgroup.mem_centralizer_iff.mp hgc x hx) L
  exact false_of_almostSimple_of_proper_connected_closure Gc hGc H hd hconn hne hproper


end Langlands.RealCoveringGroups