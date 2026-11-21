import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticChartGeneration
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeBaseChange
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemePoints
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Geometric connectedness of the symplectic group -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open TauCeti.GeneralLinear
open scoped CategoryTheory.MonObj

namespace Langlands.ClassicalAndExceptionalGroups

universe u

variable (K : Type u) [Field K] (r : ℕ)

private theorem symplecticBlockOpen_irreducible :
    IrreducibleSpace (symplecticBlockOpen K r).toScheme := by
  let : IsDomain (CoordinateRing K r) :=
    Localization.Away.isDomain (Matrix.det_mvPolynomialX_ne_zero (Fin r) K)
  let : IsDomain (coordinateHopfAlgebra K r) :=
    (coordinateHopfAlgebraAlgEquiv K r).symm.toRingEquiv.isDomain
  apply (symplecticBlockOpenIso K r).hom.homeomorph.irreducibleSpace_iff.mpr
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
open MonObj MonoidalCategory CartesianMonoidalCategory in
private theorem symplecticGroupScheme_connected_of_isAlgClosed [IsAlgClosed K] :
    ConnectedSpace ((symplecticGroupScheme K r).X.left : Scheme.{u}) := by
  let S := Spec (CommRingCat.of K)
  let G := symplecticGroupScheme K r
  let X := G.X.left
  let f := G.X.hom
  let U := symplecticBlockOpen K r
  let pt := Scheme.asOver S S
  let m := symplecticMatrixPointEquiv K K r
  let x₀ : S := IsLocalRing.closedPoint K
  let : Smooth f := symplecticGroupScheme_smooth K r
  let : LocallyOfFiniteType f := inferInstance
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let : IrreducibleSpace U.toScheme := symplecticBlockOpen_irreducible K r
  have hU : _root_.IsPreconnected (U : Set X) := by
    have h := (isPreconnected_univ (α := U.toScheme)).image U.ι U.ι.continuous.continuousOn
    rwa [Set.image_univ, Scheme.Opens.range_ι] at h
  have hpt : pt.hom = 𝟙 S := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 S
    exact Spec.map_id _
  let unitIso : 𝟙_ (Over S) ≅ pt :=
    Over.isoMk (Iso.refl S) (by simp [hpt])
  have translate (a b : pt ⟶ G.X) :
      (GrpObj.mulRight (unitIso.hom ≫ b)).hom.left (a.left x₀) = (a * b).left x₀ := by
    have h : (unitIso.hom ≫ a) ≫ (GrpObj.mulRight (unitIso.hom ≫ b)).hom =
        unitIso.hom ≫ (a * b) := by
      rw [MonObj.comp_mul, Hom.mul_def]
      change (unitIso.hom ≫ a) ≫ lift (𝟙 G.X) (toUnit G.X ≫ unitIso.hom ≫ b) ≫ μ[G.X] =
        lift (unitIso.hom ≫ a) (unitIso.hom ≫ b) ≫ μ[G.X]
      simp only [comp_lift_assoc, Category.comp_id, comp_toUnit_assoc, toUnit_unit, Category.id_comp]
    have hleft : unitIso.hom.left = 𝟙 S := rfl
    have hvalue := congrArg (fun p : 𝟙_ (Over S) ⟶ G.X ↦ p.left x₀) h
    simp only [Over.comp_left, Scheme.Hom.comp_apply, hleft] at hvalue
    exact hvalue
  let e := (1 : pt ⟶ G.X).left x₀
  have he : e ∈ U := (symplecticMatrixPointEquiv_mem_blockOpen_iff K r K 1 x₀).mpr (by
    rw [map_one]
    change IsUnit ((1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K).toBlocks₁₁)
    rw [show (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K).toBlocks₁₁ = 1 by
      ext i j
      simp [Matrix.toBlocks₁₁, Matrix.one_apply]]
    exact isUnit_one)
  have hUcomp := hU.subset_connectedComponent he
  have hclosed : closedPoints X ⊆ connectedComponent e := by
    intro x hx
    let p : pt ⟶ G.X := Over.homMk (pointOfClosedPoint f x hx)
      ((pointOfClosedPoint_comp f x hx).trans hpt.symm)
    have hp : p.left x₀ = x := pointOfClosedPoint_apply f x hx x₀
    obtain ⟨a, b, ha, hb, haU, hbU, hab⟩ :=
      exists_symplectic_block_chart_mul (m p).val (m p).property
    have hchart (z : Matrix.symplecticGroup (Fin r) K) (hz : IsUnit z.val.toBlocks₁₁) :
        (m.symm z).left x₀ ∈ U :=
      (symplecticMatrixPointEquiv_mem_blockOpen_iff K r K (m.symm z) x₀).mpr (by
        change IsUnit (m (m.symm z)).val.toBlocks₁₁
        rw [m.apply_symm_apply]
        exact hz)
    let q := m.symm ⟨a, ha⟩
    let s := m.symm ⟨b, hb⟩
    have hqU : q.left x₀ ∈ U := hchart ⟨a, ha⟩ haU
    have hsU : s.left x₀ ∈ U := hchart ⟨b, hb⟩ hbU
    have hprod : q * s = p := by
      apply m.injective
      rw [map_mul]
      change m (m.symm ⟨a, ha⟩) * m (m.symm ⟨b, hb⟩) = m p
      rw [m.apply_symm_apply, m.apply_symm_apply]
      exact Subtype.ext hab
    let t := (GrpObj.mulRight (unitIso.hom ≫ s)).hom.left
    have hsImg : s.left x₀ ∈ t '' (U : Set X) :=
      ⟨e, he, (translate 1 s).trans (congrArg (fun a : pt ⟶ G.X ↦ a.left x₀) (one_mul s))⟩
    have hxImg : x ∈ t '' (U : Set X) :=
      ⟨q.left x₀, hqU, (translate q s).trans ((congrArg (fun a : pt ⟶ G.X ↦ a.left x₀) hprod).trans hp)⟩
    have himage := (hU.image t t.continuous.continuousOn).subset_connectedComponent hsImg hxImg
    rw [connectedComponent_eq (hUcomp hsU)]
    exact himage
  have h := closure_minimal hclosed isClosed_connectedComponent
  rw [closure_closedPoints] at h
  have htop : connectedComponent e = Set.univ := Set.univ_subset_iff.mp h
  exact connectedSpace_iff_univ.mpr (by simpa only [htop] using isConnected_connectedComponent (x := e))

private theorem symplecticGroupScheme_connected :
    ConnectedSpace ((symplecticGroupScheme K r).X.left : Scheme.{u}) := by
  let Ω := AlgebraicClosure K
  let f := (symplecticGroupScheme K r).X.hom
  let g := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let : ConnectedSpace ↥(pullback f g) :=
    (symplecticSchemeBaseChangeIso K Ω r).hom.homeomorph.connectedSpace_iff.mpr
      (symplecticGroupScheme_connected_of_isAlgClosed Ω r)
  exact (pullback.fst f g).surjective.connectedSpace (pullback.fst f g).continuous

/-- The symplectic group scheme is geometrically connected over any field.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_connected
-/
theorem symplecticGroupScheme_geometricallyConnected :
    GeometricallyConnected (symplecticGroupScheme K r).X.hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro T _ x
  obtain ⟨f, rfl⟩ := Spec.map_surjective x
  let : Algebra K T := f.hom.toAlgebra
  exact (symplecticSchemeBaseChangeIso K T r).hom.homeomorph.connectedSpace_iff.mpr
    (symplecticGroupScheme_connected T r)

end Langlands.ClassicalAndExceptionalGroups
