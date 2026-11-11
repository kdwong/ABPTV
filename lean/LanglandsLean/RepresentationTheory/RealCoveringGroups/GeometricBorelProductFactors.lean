import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelInducingFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness

/-!
# Smooth global factors for the original geometric Borel

The original geometric Borel projection supplies finite and positive
Cartan factors. The Cartan involution negates the torus differential image.
The Borel and compact inclusion differentials are therefore complementary,
and the original real group has smooth Borel and compact factors.

The multiplicative notation on the additive torus tangent coordinates
expresses an additive logarithm as a group homomorphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)
local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance geometricBorelProductPointTopologicalGroup (A : Grp (Over S)) [IsAffine A.X.left] [Smooth A.X.hom] :
    IsTopologicalGroup (pt ⟶ A.X) := topologicalGroup_of_lieGroup (Chart A) ∞

local instance geometricBorelProductAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem realGroupHom_smooth {A G : Grp (Over S)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (j : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom) := by
  let k := j.hom.hom.left
  let : k.IsOver S := ⟨j.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom j.hom.hom
    infer_instance
  exact contMDiff_realPointsMap A.X.left k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The same original Borel inducing maps and global smooth factors may be
chosen with the finite map restricting to the identity on the original
compact Cartan. The torus section and projection prove this normalization
for these same witnesses.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_smooth_product_factors_with_cartan_retraction
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
      ∀ (f : a.root → S₂ →* (pt ⟶ G.X))
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G),
        (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) → (∀ α, f α ≠ 1) →
        (∀ α (X : GroupLieAlgebra I₂ S₂),
          LieGroups.homLieDifferential (I := I₂) (J := Chart G) (f α) X =
            φ α (sl2TangentLieEquiv X)) →
        (∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ)) →
        (∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) →
        ∀ (ϑ : G ⟶ G) (_hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
          (_hreal : ∀ x, θ x = x ≫ ϑ.hom.hom),
          @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
            {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z} →
          borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
          ∀ {EB EK : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
            [FiniteDimensional ℝ EB] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
            [FiniteDimensional ℝ EK]
            [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
            [ChartedSpace EK (cartanFixedSubgroup θ)]
            [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)],
            ∃ m : Q →* compactCartanIntersection θ Q,
              ∃ logA : Q →* Multiplicative (Model A),
              Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞
                (fun y ↦ (logA y).toAdd) ∧
              (∀ y : Q, (y : pt ⟶ G.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                  (m y : pt ⟶ G.X) ∈
                    Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
              (∀ x : compactCartanIntersection θ Q,
                m (Subgroup.inclusion
                  ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  ∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA EB EK _ _ _ _ _ _ _ _ _ _
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hreal hc
  obtain ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp,
      hcomp, hBi, hrange⟩ :=
    exists_geometricBorel_inducing_factors B T hB hBclosed hT hSplit hTB a ha
      f φ hf hfn hφ hE hF ϑ hϑ θ hreal hA 𝓘(ℝ, EB)
  let i : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let pR : (pt ⟶ C.X) →* (pt ⟶ A.X) := ((yonedaGrp.map p).app (op pt)).hom
  let sR : (pt ⟶ A.X) →* (pt ⟶ C.X) := ((yonedaGrp.map s).app (op pt)).hom
  have hi : IsClosedEmbedding i :=
    isClosedEmbedding_realPoints_closedImmersion B.arrow.hom.hom
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_realPoints_closedImmersion T.arrow.hom.hom
  let e : Q ≃* (pt ⟶ C.X) := (MonoidHom.ofInjective hi.injective).symm
  have hep (x : pt ⟶ C.X) : e (i.rangeRestrict x) = x :=
    (MonoidHom.ofInjective hi.injective).symm_apply_apply x
  have hei (b : Q) : i.rangeRestrict (e b) = b :=
    (MonoidHom.ofInjective hi.injective).apply_symm_apply b
  have heval (b : Q) : i (e b) = (b : pt ⟶ G.X) :=
    MonoidHom.apply_ofInjective_symm hi.injective b
  let pB := pR.comp e.toMonoidHom
  let sB := i.rangeRestrict.comp sR
  have hps : pB.comp sB = MonoidHom.id (pt ⟶ A.X) := by
    apply MonoidHom.ext
    intro t
    change pR (e (i.rangeRestrict (sR t))) = t
    rw [hep]
    change (t ≫ s.hom.hom) ≫ p.hom.hom = t
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp, Grp.id_hom_hom, Category.comp_id]
  have hsj : Q.subtype.comp sB = j := by
    apply MonoidHom.ext
    intro t
    change (t ≫ s.hom.hom) ≫ B.arrow.hom.hom = t ≫ T.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hs]
  have hθ : ContMDiff (Chart G) (Chart G) ∞ θ := by
    have heq : (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) =
        (show (pt ⟶ G.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map ϑ).app (op pt)).hom) := funext hreal
    rw [heq]
    exact realGroupHom_smooth ϑ
  have hinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hθi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    have heq : (θ.symm : (pt ⟶ G.X) → (pt ⟶ G.X)) = θ := by
      funext x
      apply θ.injective
      rw [θ.apply_symm_apply, hinv]
    rw [heq]
    exact hθ
  have hjinv (t : pt ⟶ A.X) : θ (j t) = (j t)⁻¹ := by
    have h := (cartanInvolution_inverts_splitCartan G T hT hSplit ϑ hϑ θ hreal Q hA).1
    change θ (t ≫ T.arrow.hom.hom) = (t ≫ T.arrow.hom.hom)⁻¹
    rw [hreal, Category.assoc, h, GrpObj.comp_inv]
  have hneg (x : a) : mulAutDifferential θ hθ hθi (x : Tangent G) = -(x : Tangent G) := by
    obtain ⟨v, hv⟩ := (show (x : Tangent G) ∈
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range from
        ha.symm ▸ x.property)
    change mfderiv (Chart G) (Chart G) θ 1 (x : Tangent G) = -(x : Tangent G)
    rw [← hv]
    exact mfderiv_one_negates_image_of_inverts j (realGroupHom_smooth T.arrow) θ hθ hjinv v
  have hKi : ContMDiff 𝓘(ℝ, EK) (Chart G) ∞ K.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hsum := bijective_tangent_sum_cartanFixedSubgroup θ hinv hθ hθi Q hBi hKi
    a hneg H hreg hrange
  have hMK : M = Q ⊓ K := compactCartanIntersection_eq θ Q
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G T hT hSplit θ Q hA
  let : Finite ↥(Q ⊓ K) := by
    rw [← hMK]
    exact hfinite
  let : DiscreteTopology ↥(Q ⊓ K) := Finite.instDiscreteTopology
  let m' : Q →* ↥(Q ⊓ K) :=
    { toFun := fun b ↦ ⟨m b, hMK ▸ (m b).property⟩
      map_one' := Subtype.ext (congrArg (fun x : M ↦ (x : pt ⟶ G.X)) (map_one m))
      map_mul' := fun b c ↦
        Subtype.ext (congrArg (fun x : M ↦ (x : pt ⟶ G.X)) (map_mul m b c)) }
  have hm' : Continuous m' := hmc.subtype_val.subtype_mk _
  have hM (x : ↥(Q ⊓ K)) : (x : pt ⟶ G.X) ^ 2 = 1 := by
    let y : M := ⟨x, hMK.symm ▸ x.property⟩
    exact congrArg (fun z : M ↦ (z : pt ⟶ G.X)) (hsquare y)
  have hMr : Q ⊓ K ≤ j.range := by
    rw [← hMK]
    change compactCartanIntersection θ Q ≤ subgroupSchemePoints G T pt
    rw [← hA]
    exact inf_le_left
  let coordinates := LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
  let aPositive (b : Q) : pt ⟶ A.X :=
    lieGroupExp (I := Chart A) (coordinates.symm (logA b).toAdd)
  have haPositive (b : Q) : aPositive b ∈ connectedComponent (1 : pt ⟶ A.X) := by
    have h := (contMDiff_lieGroupExp_smul (I := Chart A)
      (coordinates.symm (logA b).toAdd)).continuous.mapsTo_connectedComponent
        (0 : ℝ) (show (1 : ℝ) ∈ connectedComponent (0 : ℝ) by
          rw [PreconnectedSpace.connectedComponent_eq_univ]
          trivial)
    simpa [aPositive, zero_smul, lieGroupExp_zero, one_smul] using h
  have hfactors (b : Q) : (m' b : pt ⟶ G.X) * j (aPositive b) = j (pB b) := by
    have h := hfactor (e b)
    change (m (i.rangeRestrict (e b)) : pt ⟶ G.X) *
      j (aPositive (i.rangeRestrict (e b))) = j (pB b) at h
    rw [hei] at h
    exact h
  have hcomponents (b : Q) :
      (b : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
        j (pB b) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) := by
    have h := hcomp (e b)
    change i (e b) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
      j (pB b) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) at h
    rwa [heval] at h
  have hpi (x : ↥(Q ⊓ K)) : j (pB (Subgroup.inclusion inf_le_left x)) =
      (x : pt ⟶ G.X) := by
    obtain ⟨t, ht⟩ := hMr x.property
    have hst : sB t = Subgroup.inclusion inf_le_left x := by
      apply Subtype.ext
      exact (DFunLike.congr_fun hsj t).trans ht
    rw [← hst]
    exact (congrArg j (DFunLike.congr_fun hps t)).trans ht
  have hret' := retraction_of_splitTorus_factorization A hSplit (Q ⊓ K)
    j hj.injective hM hMr pB (Subgroup.inclusion inf_le_left) hpi
      m' aPositive haPositive hfactors
  have hret (x : M) :
      m (Subgroup.inclusion (hMK.le.trans inf_le_left) x) = x := by
    let y : ↥(Q ⊓ K) := ⟨x, hMK ▸ x.property⟩
    apply Subtype.ext
    exact congrArg (fun z : ↥(Q ⊓ K) ↦ (z : pt ⟶ G.X)) (hret' y)
  have hQclosed : IsClosed (Q : Set (pt ⟶ G.X)) := hi.isClosed_range
  have hKcompact : IsCompact (K : Set (pt ⟶ G.X)) := by
    simpa using (isCompact_range
      (continuous_subtype_val : Continuous (fun x : K ↦ (x : pt ⟶ G.X))))
  have hmeet := (cartanFixedSubgroup_connectedComponent_of_compact_realForm
    G ϑ hϑ θ hreal hc).1
  obtain ⟨b, k, hbs, hks, hbk, honK⟩ :=
    exists_smooth_factors_of_splitTorus_projection A hSplit Q K hQclosed hKcompact
      hBi hKi hmeet j hj.injective hj.continuous hM hMr pB sB hps hsj m' hm'
        aPositive haPositive hfactors hcomponents hsum
  refine ⟨m, logA, hmc, hlogs, hmcomp, hret, b, k, hbs, hks, ?_, honK⟩
  intro g
  refine ⟨(hbk g).1, ?_, (hbk g).2.2.1, (hbk g).2.2.2⟩
  apply Subtype.ext
  exact congrArg (fun x : ↥(Q ⊓ K) ↦ (x : pt ⟶ G.X)) (hbk g).2.1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original geometric Borel and compact fixed subgroup admit smooth
global product factors under the original split Cartan and integrated
rank-one hypotheses, together with the finite Cartan projection and smooth
additive split logarithm on that Borel. The Borel factor has trivial finite Cartan factor
and lies in the ambient identity component. The compact factor lies in
the same ambient component as the original point.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_smooth_product_factors
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
      ∀ (f : a.root → S₂ →* (pt ⟶ G.X))
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G),
        (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) → (∀ α, f α ≠ 1) →
        (∀ α (X : GroupLieAlgebra I₂ S₂),
          LieGroups.homLieDifferential (I := I₂) (J := Chart G) (f α) X =
            φ α (sl2TangentLieEquiv X)) →
        (∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ)) →
        (∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) →
        ∀ (ϑ : G ⟶ G) (_hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
          (_hreal : ∀ x, θ x = x ≫ ϑ.hom.hom),
          @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
            {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z} →
          borelThetaIntersection θ Q = subgroupSchemePoints G T pt →
          ∀ {EB EK : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
            [FiniteDimensional ℝ EB] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
            [FiniteDimensional ℝ EK]
            [ChartedSpace EB Q] [LieGroup 𝓘(ℝ, EB) ∞ Q]
            [ChartedSpace EK (cartanFixedSubgroup θ)]
            [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)],
            ∃ m : Q →* compactCartanIntersection θ Q,
              ∃ logA : Q →* Multiplicative (Model A),
              Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞
                (fun y ↦ (logA y).toAdd) ∧
              (∀ y : Q, (y : pt ⟶ G.X) ∈
                Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                  (m y : pt ⟶ G.X) ∈
                    Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  ∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let Q := subgroupSchemePoints G B pt
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  intro a _ _ ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA EB EK _ _ _ _ _ _ _ _ _ _
  obtain ⟨m, logA, hmc, hlogs, hmcomp, _, b, k, hbs, hks, hbk, honK⟩ :=
    exists_geometricBorel_smooth_product_factors_with_cartan_retraction
      B T hB hBclosed hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA
        (EB := EB) (EK := EK)
  exact ⟨m, logA, hmc, hlogs, hmcomp, b, k, hbs, hks, hbk, honK⟩

end Langlands.RealCoveringGroups
