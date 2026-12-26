import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCentralizerGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicIsogenyCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexTorusCharacterValues
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter

/-! # The original center bound for Cartan determinant two -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold ContDiff

local notation "RR" => CommRingCat.of ℝ
local notation "Base" => Spec RR
local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

open scoped RealGroupPoints

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The center on every test scheme factors through the original split
torus when its Lie algebra contains the given regular split Cartan element.

Blueprint: unitary_shimura.geometric_center_split_cartan
-/
theorem center_le_splitTorus_points_on_testScheme
    (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over Base))) :
    let T := (P : Grp (Over Base))
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP
    letI : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth T.X.hom := hT.smooth
    let j : RP T →* RP G := ((yonedaGrp.map P.arrow).app (op (specOver ℝ ℝ))).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range =
        a.toSubmodule →
      ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
      ∀ U : Over Base, Subgroup.center (U ⟶ G.X) ≤ subgroupSchemePoints G P U := by
  dsimp only
  let T := (P : Grp (Over Base))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  intro a _ _ ha H hreg U x hx
  have he := algebraicRealPointCentralizer_exp_eq_splitTorus_of_regular_roots P hP hT a ha H hreg
  let s : RP G := lieGroupExp (I := Chart G) (H : Tangent G)
  change algebraicRealPointCentralizer G s = P at he
  rw [← he, algebraicRealPointCentralizer, mem_subgroupSchemePoints_equalizer_iff]
  change x ≫ conjugationByRealPoint G.X.left s = x ≫ 𝟙 G.X
  rw [comp_conjugationByRealPoint, Category.comp_id,
    Subgroup.mem_center_iff.mp hx (realBaseStructureMap U ≫ s),
    mul_assoc, mul_inv_cancel, mul_one]

end

section

open _root_.AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj Manifold

attribute [local instance] realPointsTopology realPointsChartedSpace realPoints_lieGroup
  adjointWeightAmbientAffine realPoints_t2Space

local notation "RR" => CommRingCat.of ℝ
local notation "Base" => Spec RR
local notation "IG" G:arg => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A torus character with a nonzero algebraic adjoint weight vector takes
the value one at a complex point whose image is central.

Blueprint: unitary_shimura.geometric_center_root_characters
-/
theorem characterCoordinate_eq_one_of_complex_center
    (G T : Scheme) [G.Over Base] [IsAlgebraicGroup G Base] [Smooth (G ↘ Base)]
    [T.Over Base] [GrpObj (T.asOver Base)] [IsAffine T]
    (j : T ⟶ G) [j.IsOver Base]
    (χ : CharacterGroup RR (Grp.mk (T.asOver Base)))
    (v : GroupLieAlgebra (IG G) (points ℝ G ℝ)) (hv : v ≠ 0)
    (hweight : IsAlgebraicAdjointWeight G T j χ v)
    (p : points ℝ T ℂ) (hp : p ≫ j.asOver Base ∈ Subgroup.center (points ℝ G ℂ)) :
    pointAlgHom T p (characterCoordinate RR χ) = 1 := by
  let : Algebra ℝ Γ(G, ⊤) :=
    AlgHomPointsPresheaf.gammaAlgebra RR (G.asOver Base)
  let A := Grp.mk (G.asOver Base)
  let : IsAffine A.X.left := inferInstanceAs (IsAffine G)
  let : Smooth A.X.hom := inferInstanceAs (Smooth (G ↘ Base))
  let z := points.map ℝ G (TrivSqZeroExt.inlAlgHom ℝ ℂ ℂ) (p ≫ j.asOver Base)
  have hz : z ∈ Subgroup.center (points ℝ G (DualNumber ℂ)) := by
    have h := complexPoint_map_mem_center A (p ≫ j.asOver Base) hp (DualNumber ℂ)
    exact h
  let q := (realPointTangent G (1 : points ℝ G ℝ) v).val
  let c := pointAlgHom T p (characterCoordinate RR χ)
  let w := points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1) q
  have he : MulAut.conj z w = points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c) q :=
    hweight ℂ p
  rw [MulAut.conj_apply, ← Subgroup.mem_center_iff.mp hz w,
    mul_assoc, mul_inv_cancel, mul_one] at he
  have hn : ∃ a : Γ(G, ⊤), (pointAlgHom G q a).snd ≠ 0 := by
    by_contra! h
    apply hv
    apply injective_realPointTangent_one G
    apply Subtype.ext
    apply (pointAlgHomEquiv G).injective
    change pointAlgHom G q =
      pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) 0).val
    apply AlgHom.ext
    intro a
    change pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) v).val a =
      pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) 0).val a
    rw [pointAlgHom_realTangent_coordinates, pointAlgHom_realTangent_coordinates, map_zero]
    apply TrivSqZeroExt.ext
    · rfl
    · have hh := h a
      change (pointAlgHom G (realPointTangent G (1 : points ℝ G ℝ) v).val a).snd = 0 at hh
      rw [pointAlgHom_realTangent_coordinates] at hh
      exact hh
  obtain ⟨a, ha⟩ := hn
  have hs := congrArg (fun t : points ℝ G (DualNumber ℂ) ↦ (pointAlgHom G t a).snd) he
  change (pointAlgHom G
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) 1) q) a).snd =
    (pointAlgHom G
      (points.map ℝ G (dualNumberBaseChange (Algebra.ofId ℝ ℂ) c) q) a).snd at hs
  simp only [pointAlgHom_points_map, AlgHom.comp_apply, dualNumberBaseChange_apply,
    TrivSqZeroExt.snd_mk] at hs
  exact (mul_right_cancel₀ ((map_ne_zero (Algebra.ofId ℝ ℂ)).mpr ha) hs).symm

end

section

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.Tori LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix

local notation "R" => CommRingCat.of ℝ
local notation "Base" => Spec R
local notation "RP" G:arg => (specOver ℝ ℝ ⟶ (Grp.X G))
local notation "CP" G:arg => (specOver ℝ ℂ ⟶ (Grp.X G))
local notation "Chart" G:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- If the simple-root pairing matrix has absolute determinant one or two,
its determinant bounds the center on complex points of the original group.

Blueprint: unitary_shimura.geometric_center_cartan_bound
-/
theorem finite_and_card_complexCenter_le_of_cartanDet
    (G : Grp (Over Base)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsKilling ℝ (Tangent G)]
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over Base))) :
    let T := (P : Grp (Over Base))
    letI : IsClosedImmersion P.arrow.hom.hom.left := hP
    letI : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    letI : Smooth T.X.hom := hT.smooth
    letI : P.arrow.hom.hom.left.IsOver Base := ⟨Over.w P.arrow.hom.hom⟩
    let j : RP T →* RP G := ((yonedaGrp.map P.arrow).app (op (specOver ℝ ℝ))).hom
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] (e : Tangent T ≃ₗ[ℝ] a),
      (∀ v, (e v : Tangent G) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j v) →
      ∀ (χ : a.root → CharacterGroup R T) (c : a.root → CocharacterGroup R T),
      (∀ α v, characterTangentFunctional T (χ α) v = α.1 (e v)) →
      (∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) →
      (∀ α, ∃ X : Tangent G, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left T.X.left P.arrow.hom.hom.left (χ α) X) →
      ∀ (b : (IsKilling.rootSystem a).Base) [DecidableEq b.support],
      b.cartanMatrix.det ≠ 0 →
      b.cartanMatrix.det.natAbs ≤ 2 →
      Finite (Subgroup.center (CP G)) ∧
        Nat.card (Subgroup.center (CP G)) ≤ b.cartanMatrix.det.natAbs := by
  classical
  dsimp only
  let T := (P : Grp (Over Base))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine T.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth T.X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver Base := ⟨Over.w P.arrow.hom.hom⟩
  intro a _ _ e he χ c hχ hc hX b _ hd hcard
  let j : RP T →* RP G := ((yonedaGrp.map P.arrow).app (op (specOver ℝ ℝ))).hom
  have he' (v : Tangent T) : (e v : Tangent G) =
      LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j v := he v
  have ha : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) j).toLinearMap.range =
      a.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      change LieGroups.homLieDifferential j v ∈ a.toSubmodule
      rw [← he' v]
      exact (e v).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, (he' _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  let Q := IsKilling.rootSystem a
  let v (i : b.support) := e.symm (b.toCoweightBasis i)
  have hv (i : b.support) :
      v i = mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap (c i))
        (1 : ℝˣ) (1 : ℝ) := by
    apply e.injective
    rw [hc]
    simp [v]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := (b.toCoweightBasis.map e.symm).span_eq
  let M := b.cartanMatrix.transpose
  have hM (i j : b.support) : characterTangentFunctional T (χ j) (v i) = (M i j : ℝ) := by
    rw [hχ, hv, hc]
    exact (Q.algebraMap_pairingIn ℤ j i).symm
  have hdet : M.det = b.cartanMatrix.det := Matrix.det_transpose _
  obtain ⟨hfin, hbound⟩ := finite_and_card_complexPoints_trivial_on_characters T hT
    (fun i : b.support ↦ χ i) (fun i : b.support ↦ c i) v hv hspan M hM
    (hdet.symm ▸ hd) (hdet.symm ▸ hcard)
  let Z := Subgroup.center (CP G)
  let D := {t : CP T | ∀ i : b.support, pointAlgHom T.X.left t (characterCoordinate R (χ i)) = 1}
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) (fun i ↦ by
      by_contra! hz
      exact a.isNonZero_coe_root i (funext hz))
  have hpre (z : Z) : ∃ t : CP T, t ≫ P.arrow.hom.hom = (z : CP G) := by
    have hz := center_le_splitTorus_points_on_testScheme G P hP hT a ha H hH
      (specOver ℝ ℂ) z.property
    exact (mem_subgroupSchemePoints_iff G P (specOver ℝ ℂ) z.val).mp hz
  let lift (z : Z) := (hpre z).choose
  have hlift (z : Z) : lift z ≫ P.arrow.hom.hom = (z : CP G) := (hpre z).choose_spec
  let w (z : Z) : D := ⟨lift z, fun i ↦ by
    obtain ⟨X, hne, hw⟩ := hX i
    apply characterCoordinate_eq_one_of_complex_center G.X.left T.X.left
      P.arrow.hom.hom.left (χ i) X hne hw
    change lift z ≫ P.arrow.hom.hom ∈ Z
    rw [hlift]
    exact z.property⟩
  have hw : Function.Injective w := by
    intro z z' hh
    apply Subtype.ext
    simpa only [w, hlift] using congrArg (fun t : D ↦ t.val ≫ P.arrow.hom.hom) hh
  let : Finite D := hfin
  exact ⟨Finite.of_injective w hw, (Nat.card_le_card_of_injective w hw).trans (hdet ▸ hbound)⟩

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure finiteDimensionalGroupLieAlgebra

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (S ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- In the original Section 5 setting, a common Cartan type of determinant
two gives a splitting Cartan of that type and bounds the complex center.

Blueprint: unitary_shimura.original_cartan_center_bound
-/
theorem exists_original_antiFixed_cartan_and_card_complexCenter_le_two
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected (G.X.left ↘ Spec R)]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [ConnectedSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hdetType : t.cartanMatrix.det = 2)
    (hType : ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)] [LieAlgebra.IsSimple ℝ (Tangent G)]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
      (_ : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent G) = -(x : Tangent G)),
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b t) :
    ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a (Tangent G)) (hsl : LieAlgebra.IsSimple ℝ (Tangent G)),
      letI := ha
      letI := htri
      letI := hsl
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b t ∧
        Finite (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ∧
        Nat.card (Subgroup.center (specOver ℝ ℂ ⟶ G.X)) ≤ 2 := by
  classical
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  let B := subgroupSchemePoints G B₀ S
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let TT := (T : Grp (Over (Spec R)))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine TT.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth TT.X.hom := hSplit.smooth
  let : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, hi, hneg, hlength, hG2, eA, heA, hχd, hcd, hgen⟩ :=
      exists_original_metaplectic_root_criterion G T hT hSplit ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := ha
  let := hrad
  letI htri := hR.2.2.2.2.1
  letI hsl := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let Q := IsKilling.rootSystem a
  obtain ⟨b, hb⟩ := hType a hs hsi hneg
  have hdet : b.cartanMatrix.det = 2 := by
    rw [Langlands.RootData.det_cartanMatrix_eq_of_hasCartanType Q b t hb, hdetType]
  have hX (α : a.root) : ∃ X : Tangent G, X ≠ 0 ∧
      IsAlgebraicAdjointWeight G.X.left TT.X.left T.arrow.hom.hom.left (χ α) X :=
    ⟨φ α sl2E, (sl2Hom_imageTriple (φ α) ((hR.2.2.2.2.2 α).1.2.1)).e_ne_zero, (hχ α).2⟩
  obtain ⟨hfin, hcard⟩ := finite_and_card_complexCenter_le_of_cartanDet G T hT.1 hSplit
    a eA heA χ c hχd hcd hX b (by rw [hdet]; norm_num) (by rw [hdet]; decide)
  rw [hdet] at hcard
  exact ⟨a, ha, htri, hsl, b, hb, hfin, hcard⟩

end Langlands.RealCoveringGroups
