import LanglandsLean.AlgebraicGroups.Tori.SplitTorusBaseChange
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRealPointCentralizer

/-! # Geometric maximality from an algebraic centralizer

Scalar extension preserves the equalizer defining the centralizer of a real
point. If a closed split torus is that centralizer, a larger complex torus
would also centralize the point and hence be contained in the original torus
after scalar extension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.RealCoveringGroups

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeSubgroup_equalizer {S T : Scheme.{u}} (b : T ⟶ S)
    {A C : Grp (Over S)} (f g : A ⟶ C) :
    baseChangeSubgroup b A (equalizerSubobject f g) =
      equalizerSubobject (((Over.pullback b).mapGrp).map f) (((Over.pullback b).mapGrp).map g) := by
  let F := (Over.pullback b).mapGrp
  let U := Grp.forget (Over T)
  let : PreservesLimitsOfShape WalkingParallelPair (F ⋙ U) := by
    change PreservesLimitsOfShape WalkingParallelPair (Grp.forget (Over S) ⋙ Over.pullback b)
    infer_instance
  let : PreservesLimitsOfShape WalkingParallelPair F :=
    preservesLimitsOfShape_of_reflects_of_preserves F U
  let : Mono (F.map (equalizerSubobject f g).arrow) := by
    apply U.mono_of_mono_map
    change Mono ((Over.pullback b).map (equalizerSubobject f g).arrow.hom.hom)
    let : Mono (equalizerSubobject f g).arrow.hom.hom :=
      inferInstanceAs (Mono ((Grp.forget (Over S)).map (equalizerSubobject f g).arrow))
    infer_instance
  let e := (F.mapIso (equalizerSubobjectIso f g)).trans (PreservesEqualizer.iso F f g)
  unfold baseChangeSubgroup
  apply Subobject.mk_eq_mk_of_comm _ _ e
  change F.map (equalizerSubobjectIso f g).hom ≫
    equalizerComparison f g F ≫ equalizer.ι (F.map f) (F.map g) =
      F.map (equalizerSubobject f g).arrow
  rw [equalizerComparison_comp_π, ← Functor.map_comp, equalizerSubobject_arrow]

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

attribute [local instance] Langlands.AlgebraicGeometry.originalCompactComponentsOver
local instance centralizerBaseChangeGrp (G : Grp (Over S)) : GrpObj (G.X.left.asOver S) := G.grp

set_option backward.isDefEq.respectTransparency false in
/-- After base change, every commutative subgroup containing the algebraic
centralizer of a real point also centralizes that point and equals the
base-changed centralizer, provided the real point belongs to the centralizer. -/
theorem le_baseChangeSubgroup_of_algebraicRealPointCentralizer
    {T : Scheme} (b : T ⟶ S) (G : Grp (Over S)) (P : Subobject G)
    (s : pt ⟶ (P : Grp (Over S)).X)
    (hc : algebraicRealPointCentralizer G (s ≫ P.arrow.hom.hom) = P)
    (Q : Subobject (((Over.pullback b).mapGrp).obj G))
    (hcomm : IsCommMonObj (Q : Grp (Over T)).X)
    (hPQ : baseChangeSubgroup b G P ≤ Q) :
    Q ≤ baseChangeSubgroup b G P := by
  let F := Over.pullback b
  let A := F.mapGrp.obj G
  let P' := baseChangeSubgroup b G P
  let : Mono (F.mapGrp.map P.arrow) := by
    apply (Grp.forget (Over T)).mono_of_mono_map
    change Mono (F.map P.arrow.hom.hom)
    let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map P.arrow))
    infer_instance
  let e := baseChangeSubgroupIso b G P
  let k := Subobject.ofLE P' Q hPQ
  let sG := s ≫ P.arrow.hom.hom
  let a := realBaseStructureMap G.X
  let c := a ≫ sG
  let d : (Q : Grp (Over T)).X ⟶ (Q : Grp (Over T)).X :=
    Q.arrow.hom.hom ≫ F.map a ≫ F.map s ≫ e.inv.hom.hom ≫ k.hom.hom
  have he : e.inv ≫ P'.arrow = F.mapGrp.map P.arrow := Subobject.underlyingIso_arrow _
  have htail : (e.inv ≫ k ≫ Q.arrow).hom.hom = F.map P.arrow.hom.hom := by
    rw [Subobject.ofLE_arrow, he]
    rfl
  have hd : d ≫ Q.arrow.hom.hom = Q.arrow.hom.hom ≫ F.map c := by
    dsimp only [d, c, sG]
    simp only [Category.assoc, ← Grp.comp_hom_hom, htail, Functor.map_comp]
  let f : G ⟶ G := (conjugationIsoByRealPoint G.X.left sG).hom
  have hf : f.hom.hom = c * 𝟙 G.X * c⁻¹ := by
    change conjugationByRealPoint G.X.left sG = _
    simpa only [Category.id_comp] using comp_conjugationByRealPoint G.X.left sG (𝟙 G.X)
  let c' : A.X ⟶ A.X := F.map c
  let m : (G.X ⟶ G.X) →* (A.X ⟶ A.X) := F.homMonoidHom
  have hId : m (𝟙 G.X) = 𝟙 A.X := F.map_id G.X
  have hmap : m f.hom.hom = c' * 𝟙 A.X * c'⁻¹ := by
    have h := congrArg m hf
    rw [map_mul, map_mul, map_inv, hId] at h
    exact h
  let q : (Q : Grp (Over T)).X ⟶ A.X := Q.arrow.hom.hom
  have hdc : d ≫ q = q ≫ c' := hd
  have hQ : Q.arrow ≫ F.mapGrp.map f = Q.arrow ≫ F.mapGrp.map (𝟙 G) := by
    apply Grp.hom_ext
    change q ≫ m f.hom.hom = q ≫ m (𝟙 G.X)
    simp only [hmap, hId, MonObj.comp_mul, GrpObj.comp_inv, ← hdc]
    have hqid : q ≫ 𝟙 A.X = q := Category.comp_id q
    rw [hqid]
    let i : ((Q : Grp (Over T)).X ⟶ (Q : Grp (Over T)).X) →*
        ((Q : Grp (Over T)).X ⟶ A.X) := ((yonedaGrp.map Q.arrow).app (op (Q : Grp (Over T)).X)).hom
    have hc' : d * 𝟙 (Q : Grp (Over T)).X * d⁻¹ = 𝟙 (Q : Grp (Over T)).X := by
      let : IsCommMonObj (Q : Grp (Over T)).X := hcomm
      have h := (isCommMonObj_iff_isMulCommutative (Q : Grp (Over T)).X).mp hcomm
        (Q : Grp (Over T)).X
      rw [isMulCommutative_iff.mp h d (𝟙 _), mul_inv_cancel_right]
    have h := congrArg i hc'
    rw [map_mul, map_mul, map_inv] at h
    change (d ≫ q) * (𝟙 _ ≫ q) * (d ≫ q)⁻¹ = 𝟙 _ ≫ q at h
    simpa only [Category.id_comp] using h
  have hPc : baseChangeSubgroup b G P = equalizerSubobject (F.mapGrp.map f) (F.mapGrp.map (𝟙 G)) := by
    rw [← hc]
    exact baseChangeSubgroup_equalizer b f (𝟙 G)
  rw [hPc]
  let hfac := equalizerSubobject_factors _ _ Q.arrow hQ
  exact Subobject.le_of_comm (Subobject.factorThru _ _ hfac)
    (Subobject.factorThru_arrow _ _ hfac)

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori

universe v

set_option backward.isDefEq.respectTransparency false in
private theorem isClosedSubgroupScheme_baseChange {S T : Scheme.{v}} (b : T ⟶ S)
    (G : Grp (Over S)) (P : Subobject G) (hP : IsClosedSubgroupScheme G P) :
    IsClosedSubgroupScheme (((Over.pullback b).mapGrp).obj G) (baseChangeSubgroup b G P) := by
  let A := (P : Grp (Over S))
  let F := Over.pullback b
  let φ := (F.map P.arrow.hom.hom).left
  have hs : φ ≫ pullback.snd G.X.hom b = pullback.snd A.X.hom b := by
    simp [φ, F, A, Over.pullback_map_left]
  have hf : φ ≫ pullback.fst G.X.hom b =
      pullback.fst A.X.hom b ≫ P.arrow.hom.hom.left := by
    simp [φ, F, A, Over.pullback_map_left]
  have hpull := IsPullback.of_right (h₁₁ := φ) (h₂₁ := P.arrow.hom.hom.left) (by
    rw [hs, Over.w P.arrow.hom.hom]
    exact (IsPullback.of_hasPullback A.X.hom b).flip) hf
      (IsPullback.of_hasPullback G.X.hom b).flip
  let : IsClosedImmersion φ := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) hpull.flip hP
  let : Mono (F.mapGrp.map P.arrow) := by
    apply (Grp.forget (Over T)).mono_of_mono_map
    change Mono (F.map P.arrow.hom.hom)
    let : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget (Over S)).map P.arrow))
    infer_instance
  let e := baseChangeSubgroupIso b G P
  have he : e.hom ≫ F.mapGrp.map P.arrow = (baseChangeSubgroup b G P).arrow :=
    Subobject.underlyingIso_hom_comp_eq_mk _
  have hleft := congrArg (fun r ↦ r.hom.hom.left) he
  simp only [Grp.comp_hom_hom, Over.comp_left] at hleft
  let : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over T)) ⋙ Over.forget T).map e.hom))
  change IsClosedImmersion (baseChangeSubgroup b G P).arrow.hom.hom.left
  rw [← hleft]
  change IsClosedImmersion (e.hom.hom.hom.left ≫ φ)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- If a closed split torus is the full algebraic centralizer of one of its
real points, then it is geometrically maximal.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem isGeometricMaximalTorus_of_eq_algebraicRealPointCentralizer
    [IsAlgClosure ℝ ℂ] (G : Grp (Over (Spec (CommRingCat.of ℝ)))) (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec (CommRingCat.of ℝ)))))
    (s : specOver ℝ ℝ ⟶ (P : Grp (Over (Spec (CommRingCat.of ℝ)))).X)
    (hc : algebraicRealPointCentralizer G (s ≫ P.arrow.hom.hom) = P) :
    IsGeometricMaximalTorus ℝ ℂ G P := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  let F := (Over.pullback b).mapGrp
  let T := baseChangeSubgroup b G P
  have hTc : IsClosedSubgroupScheme (F.obj G) T := isClosedSubgroupScheme_baseChange b G P hP
  have hTs : IsSplitTorus ℂ (T : Grp (Over (Spec (CommRingCat.of ℂ)))) :=
    IsSplitTorus.of_iso ℂ (baseChangeSubgroupIso b G P) hT.baseChange
  refine ⟨hP, ⟨⟨hTc, hTs⟩, ?_⟩⟩
  intro Q hQ hTQ
  exact le_baseChangeSubgroup_of_algebraicRealPointCentralizer b G P s hc Q
    hQ.2.isCommMonObj hTQ

end Langlands.RealCoveringGroups
