import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticBlockOpen
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! # Smoothness of the symplectic group scheme over a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.GeneralLinear

namespace Langlands.ClassicalAndExceptionalGroups

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open MonObj MonoidalCategory CartesianMonoidalCategory in
private theorem smooth_of_grpObj_of_nonempty_smoothLocus {K : Type u} [Field K]
    [IsAlgClosed K] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [GrpObj (Over.mk f)]
    (h : (f.smoothLocus : Set G).Nonempty) : Smooth f := by
  let : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro hbad
  obtain ⟨x, hx, hxc⟩ :=
    nonempty_inter_closedPoints hbad f.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints h f.smoothLocus.2.isLocallyClosed
  let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hxc⟩).2
  let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hyc⟩).2
  let α := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫
    (GrpObj.mulRight (A := Over.mk f) y')
  have hα : x' ≫ α.hom = y' := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, α]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have hxy : α.hom.left x = y := by
    simpa [x', y', pointEquivClosedPoint] using congr(($hα).left (IsLocalRing.closedPoint K))
  change y ∈ f.smoothLocus at hy
  rw! [← hxy, ← α.hom.left.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
    show α.hom.left ≫ f = f from α.hom.w] at hy
  exact hx hy

private theorem smooth_of_grpObj_of_nonempty_smooth_open {K : Type u} [Field K]
    {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType f] [GrpObj (Over.mk f)] (U : G.Opens)
    (hU : Nonempty U.toScheme) (hSmooth : Smooth (U.ι ≫ f)) : Smooth f := by
  let Ω := AlgebraicClosure K
  let g : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let q := pullback.snd f g
  let : Surjective g := inferInstance
  apply MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
  · exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  let : GrpObj (Over.mk q) := Over.grpObjMkPullbackSnd
  apply smooth_of_grpObj_of_nonempty_smoothLocus q
  let v := pullback.snd (U.ι ≫ f) g
  let e := pullbackRightPullbackFstIso f g U.ι
  let i := e.inv ≫ pullback.snd U.ι (pullback.fst f g)
  have hi : i ≫ q = v := by
    exact pullbackRightPullbackFstIso_inv_snd_snd f g U.ι
  let : IsOpenImmersion i := inferInstance
  let : Smooth v := smooth_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (U.ι ≫ f) g) hSmooth
  obtain ⟨x⟩ := hU
  obtain ⟨y, _⟩ := (pullback.fst (U.ι ≫ f) g).surjective x
  refine ⟨i y, ?_⟩
  change y ∈ i ⁻¹ᵁ q.smoothLocus
  rw! [Scheme.Hom.preimage_smoothLocus_eq, hi, Scheme.Hom.smoothLocus_eq_top v]
  trivial

variable (K : Type u) [Field K] (r : ℕ)

private theorem symplecticGroupScheme_locallyOfFiniteType :
    LocallyOfFiniteType (symplecticGroupScheme K r).X.hom := by
  let J := symplecticFormMatrix K r
  let I := (bilinearStabilizerHopfIdeal J).toIdeal
  apply (TauCeti.algebraFiniteType_iff_locallyOfFiniteType_hopfSpec K
    (symplecticCoordinateAlgebra K r)).mp
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I)
    (Ideal.Quotient.mkₐ_surjective K I)

private theorem symplecticBlockOpen_nonempty : Nonempty (symplecticBlockOpen K r).toScheme := by
  let A := symplecticCoordinateAlgebra K r
  let ε := Bialgebra.counitAlgHom K A
  let x := PrimeSpectrum.comap ε.toRingHom (IsLocalRing.closedPoint K)
  refine ⟨⟨x, ?_⟩⟩
  change x ∈ PrimeSpectrum.basicOpen (symplecticUpperLeftDeterminant K r)
  rw [PrimeSpectrum.mem_basicOpen]
  change ε (symplecticUpperLeftDeterminant K r) ∉ (IsLocalRing.closedPoint K).asIdeal
  rw [symplecticUpperLeftDeterminant_counit]
  exact (IsLocalRing.closedPoint K).isPrime.one_notMem

/-- The actual affine symplectic group scheme is smooth over a field.

Blueprint: classical_and_exceptional_groups.symplectic_scheme_smooth
-/
theorem symplecticGroupScheme_smooth : Smooth (symplecticGroupScheme K r).X.hom := by
  let G := symplecticGroupScheme K r
  let : LocallyOfFiniteType G.X.hom := symplecticGroupScheme_locallyOfFiniteType K r
  let : GrpObj (Over.mk G.X.hom) := (show GrpObj G.X from inferInstance)
  exact smooth_of_grpObj_of_nonempty_smooth_open G.X.hom (symplecticBlockOpen K r)
    (symplecticBlockOpen_nonempty K r) (symplecticBlockOpen_smooth K r)

end Langlands.ClassicalAndExceptionalGroups
