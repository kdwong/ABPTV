import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringPseudosphericalClassBijections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricGenuineInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DistinguishedGlobalCentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCentralCharacterTransfer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalCentralCharactersForFamily

/-! # The pseudospherical class bijections for the original real group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Classical Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

universe u

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance] fdRepModuleReal fdRepScalarTower classFDRepNorm
  classFDRepComplexNormedSpace classFDRepRealNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

private local instance originalPseudosphericalClassesConnected (G : Grp (Over S))
    [h : GeometricallyConnected G.X.hom] : GeometricallyConnected (G.X.left ↘ S) := h

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The class correspondences for the specified normalized induction,
including the global central-character comparison under corrected Lemma 5.1(1).

Blueprint: unitary_shimura.distinguished_factor
-/
def HasOriginalPseudosphericalClassBijections
    {G Ehat A : Type*} {Ghat : Type u} [Group G] [TopologicalSpace G]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat] [AddCommGroup A] [Module ℝ A]
    (W EK : Type*) [Group W] [MulAction W (A →ₗ[ℝ] ℂ)]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (B K M : Subgroup G)
    [ChartedSpace EK (C.preimage K)] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K)]
    [CompactSpace (C.preimage K)] (hMK : C.preimage M ≤ C.preimage K)
    (L : ComplexifiedPair (IG := 𝓘(ℝ, Ehat)) (IC := 𝓘(ℝ, EK)) (C.preimage K).subtype)
    (QK : ObjectProperty (FDRep ℂ (C.preimage K))) (D : ObjectProperty (FDRep ℂ (C.preimage M)))
    (m : C.preimage B →* C.preimage M) (logA : C.preimage B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) : Prop :=
  let Qhat := C.preimage B
  let Khat := C.preimage K
  let Mhat := C.preimage M
  let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat
  let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
  let res := Action.res (FGModuleCat ℂ) (Subgroup.inclusion hMK)
  let ε : Subgroup.center Ghat := ⟨C.z, z_mem_center C⟩
  let ZGen := {χ : Subgroup.center Ghat →* ℂˣ | χ ε = -1}
  ∃ (hZ : Subgroup.center Ghat ≤ Mhat)
    (χ : (A →ₗ[ℝ] ℂ) → (Z →ₐ[ℂ] ℂ))
    (r : Quotient (isIsomorphicSetoid QK.FullSubcategory) ≃
      Quotient (isIsomorphicSetoid D.FullSubcategory)),
    (∀ ν ν', χ ν = χ ν' ↔ ∃ w : W, ν = w • ν') ∧
    (∀ a₀ : QK.FullSubcategory, ∃ hd : D (res.obj a₀.obj),
      r (Quotient.mk _ a₀) = Quotient.mk _ ⟨res.obj a₀.obj, hd⟩) ∧
    ∀ ν : A →ₗ[ℝ] ℂ,
      let JProp : JointRepresentation.{u} L.K g → Prop :=
        genuineHarishChandraRepresentationsContainingCompactType C K L.pair L.r QK (χ ν)
      ∃ e : Quotient (isIsomorphicSetoid QK.FullSubcategory) ≃
          JointRepresentation.IsomorphismClasses JProp,
        (∀ (a₀ : QK.FullSubcategory) (X : {X // JProp X}),
          e (Quotient.mk _ a₀) = Quotient.mk _ X ↔ (X.1.restrictGroup L.r).ContainsCompactType a₀.obj) ∧
        (∀ d₀ : D.FullSubcategory,
          ∃ (mu : Representation ℂ Khat d₀.obj) (hmu : QK (FDRep.of mu)),
            mu.comp (Subgroup.inclusion hMK) = d₀.obj.ρ ∧
            r (Quotient.mk _ ⟨FDRep.of mu, hmu⟩) = Quotient.mk _ d₀ ∧
            let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) Qhat Khat m logA d₀.obj.ρ roots ν
            let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
            let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) Qhat Khat m logA d₀.obj.ρ roots ν
            ∃ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) mu P.toRepresentation d)
              (X : JointRepresentation.{u} L.K g) (hJP : JProp X),
              X.restrictGroup L.r = distinguishedJointRepresentation (V := P.toSubmodule) hJ ∧
              (r.symm.trans e) (Quotient.mk _ d₀) =
                Quotient.mk _ ⟨X, hJP⟩) ∧
        (HasNonexceptionalPseudosphericalCenter G →
        ∃ (eM : Quotient (isIsomorphicSetoid D.FullSubcategory) ≃ ZGen),
          (∀ (d₀ : D.FullSubcategory) (z : Subgroup.center Ghat) (v : d₀.obj),
            d₀.obj.ρ (Subgroup.inclusion hZ z) v = ((eM (Quotient.mk _ d₀)).1 z : ℂ) • v) ∧
          ∃ (eKZ : Quotient (isIsomorphicSetoid QK.FullSubcategory) ≃ ZGen)
            (eJZ : JointRepresentation.IsomorphismClasses JProp ≃ ZGen),
            (∀ x, eKZ (r.symm x) = eM x ∧ eJZ ((r.symm.trans e) x) = eM x) ∧
            (∀ (a₀ : QK.FullSubcategory) (z : Subgroup.center Ghat) (v : a₀.obj),
              a₀.obj.ρ (Subgroup.inclusion (hZ.trans hMK) z) v =
                ((eKZ (Quotient.mk _ a₀)).1 z : ℂ) • v) ∧
            ∀ (X : {X // JProp X}) (z : Subgroup.center Ghat) (v : X.1.V),
              X.1.compactAction (L.r (Subgroup.inclusion (hZ.trans hMK) z)) v =
                ((eJZ (Quotient.mk _ X)).1 z : ℂ) • v)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem originalClassBijections_of_normalizedFamily
    {G Ehat A : Type*} {Ghat : Type u} [Group G] [TopologicalSpace G]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat] [AddCommGroup A] [Module ℝ A]
    (W EK : Type*) [Group W] [MulAction W (A →ₗ[ℝ] ℂ)]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat) (B K M : Subgroup G)
    [ChartedSpace EK (C.preimage K)] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage K)]
    [CompactSpace (C.preimage K)] (hMK : C.preimage M ≤ C.preimage K)
    (L : ComplexifiedPair (IG := 𝓘(ℝ, Ehat)) (IC := 𝓘(ℝ, EK)) (C.preimage K).subtype)
    (QK : ObjectProperty (FDRep ℂ (C.preimage K))) (D : ObjectProperty (FDRep ℂ (C.preimage M)))
    (m : C.preimage B →* C.preimage M) (logA : C.preimage B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ))
    (hMB : C.preimage M ≤ C.preimage B) (hZ : Subgroup.center Ghat ≤ C.preimage M)
    (hret : ∀ x : C.preimage M, m (Subgroup.inclusion hMB x) = x)
    (hlogM : logA.comp (Subgroup.inclusion hMB) = 1)
    (hFamily :
      let Qhat := C.preimage B
      let Khat := C.preimage K
      let Mhat := C.preimage M
      let g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat
      let Z := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)
      let res := Action.res (FGModuleCat ℂ) (Subgroup.inclusion hMK)
      ∃ (χ : (A →ₗ[ℝ] ℂ) → (Z →ₐ[ℂ] ℂ))
        (r : Quotient (isIsomorphicSetoid QK.FullSubcategory) ≃
          Quotient (isIsomorphicSetoid D.FullSubcategory)),
        (∀ ν ν', χ ν = χ ν' ↔ ∃ w : W, ν = w • ν') ∧
        (∀ a₀ : QK.FullSubcategory, ∃ hd : D (res.obj a₀.obj),
          r (Quotient.mk _ a₀) = Quotient.mk _ ⟨res.obj a₀.obj, hd⟩) ∧
        ∀ ν : A →ₗ[ℝ] ℂ,
          let JProp : JointRepresentation.{u} L.K g → Prop :=
            genuineHarishChandraRepresentationsContainingCompactType C K L.pair L.r QK (χ ν)
          ∃ e : Quotient (isIsomorphicSetoid QK.FullSubcategory) ≃
              JointRepresentation.IsomorphismClasses JProp,
            (∀ (a₀ : QK.FullSubcategory) (X : {X // JProp X}),
              e (Quotient.mk _ a₀) = Quotient.mk _ X ↔ (X.1.restrictGroup L.r).ContainsCompactType a₀.obj) ∧
            ∀ d₀ : D.FullSubcategory,
              ∃ (mu : Representation ℂ Khat d₀.obj) (hmu : QK (FDRep.of mu)),
                mu.comp (Subgroup.inclusion hMK) = d₀.obj.ρ ∧
                r (Quotient.mk _ ⟨FDRep.of mu, hmu⟩) = Quotient.mk _ d₀ ∧
                let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) Qhat Khat m logA d₀.obj.ρ roots ν
                let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
                let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) Qhat Khat m logA d₀.obj.ρ roots ν
                ∃ (hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) mu P.toRepresentation d)
                  (X : JointRepresentation.{u} L.K g) (hJP : JProp X),
                  X.restrictGroup L.r = distinguishedJointRepresentation (V := P.toSubmodule) hJ ∧
                  (r.symm.trans e) (Quotient.mk _ d₀) =
                    Quotient.mk _ ⟨X, hJP⟩)
    (hInducing : HasNonexceptionalPseudosphericalCenter G →
      ∃ eM : Quotient (isIsomorphicSetoid D.FullSubcategory) ≃
          {χ : Subgroup.center Ghat →* ℂˣ | χ ⟨C.z, z_mem_center C⟩ = -1},
        ∀ (d₀ : D.FullSubcategory) (z : Subgroup.center Ghat) (v : d₀.obj),
          d₀.obj.ρ (Subgroup.inclusion hZ z) v = ((eM (Quotient.mk _ d₀)).1 z : ℂ) • v) :
    HasOriginalPseudosphericalClassBijections (Ehat := Ehat) W EK C B K M hMK L QK D m logA roots := by
  unfold HasOriginalPseudosphericalClassBijections
  rcases hFamily with ⟨χ, r, horbit, hr, hClass⟩
  refine ⟨hZ, χ, r, horbit, hr, ?_⟩
  intro ν JProp
  obtain ⟨e, he, hChosen⟩ := hClass ν
  refine ⟨e, he, hChosen, ?_⟩
  intro hExc
  obtain ⟨eM, hMχ⟩ := hInducing hExc
  refine ⟨eM, hMχ, ?_⟩
  let ε : Subgroup.center Ghat := ⟨C.z, z_mem_center C⟩
  refine pseudospherical_centralCharacter_class_bijections (C.preimage K) (C.preimage M)
    hMK hZ ε QK D L.r JProp r e eM hr hMχ ?_
  intro d₀
  obtain ⟨mu, _, hres, _, hJ, X, hJP, hx, hJclass⟩ := hChosen d₀
  refine ⟨⟨X, hJP⟩, hJclass, ?_⟩
  intro z
  change ∀ v : (X.restrictGroup L.r).V,
    (X.restrictGroup L.r).compactAction (Subgroup.inclusion (hZ.trans hMK) z) v =
      ((eM (Quotient.mk _ d₀)).1 z : ℂ) • v
  rw [hx]
  intro v
  exact (normalized_distinguished_globalCentralCharacter (C.preimage B) (C.preimage K) (C.preimage M)
    hMB hMK hZ m logA d₀.obj.ρ roots ν hret hlogM mu hres (eM (Quotient.mk _ d₀)).1 (hMχ d₀) hJ z).2 v

private def originalPseudosphericalPositiveRoots
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H : a) (c : a ≃ₗ[ℝ] A) :
    Finset (A →ₗ[ℝ] ℝ) :=
  (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
    (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The normalized class correspondences on a specified geometric split Cartan.

Blueprint: unitary_shimura.distinguished_factor
-/
def HasOriginalPseudosphericalClassBijectionsOnCartan
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (θ : MulAut (pt ⟶ G.X))
    (Ehat : Type*) (Ghat : Type u) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat) : Prop :=
  let Q := subgroupSchemePoints G B pt
  let K := cartanFixedSubgroup θ
  let M := compactCartanIntersection θ Q
  let Qhat := C.preimage Q
  let Khat := C.preimage K
  let Mhat := C.preimage M
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  ∃ (nA nK nB : ℕ) (cA : ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ Q))
    (cK : ChartedSpace (Fin nK → ℝ) Khat) (cB : ChartedSpace (Fin nB → ℝ) Qhat),
    let := cA
    let := cK
    let := cB
    ∃ (hLA : LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ (borelThetaIntersection θ Q))
      (hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ Khat)
      (hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Qhat)
      (hcompact : CompactSpace Khat),
      let := hLA
      let := hLK
      let := hLB
      let := hcompact
      ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra)
        (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
        (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
        let := ha
        ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
          (rot : a.root → ℝ → Khat)
          (hR : IsNormalizedRootFamily (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
            (IA := 𝓘(ℝ, Fin nA → ℝ)) C Q K M θ hs hsi a φ rot)
          (eT : Tangent A ≃ₗ[ℝ] a) (H : a) (c₀ : a ≃ₗ[ℝ] Model A)
          (m : Qhat →* Mhat) (logA : Qhat →* Multiplicative (Model A)),
          (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
           ∀ X, (eT X : Tangent G) =
             LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
          (∀ α : a.root, α.1 H ≠ 0) ∧
          (LieGroups.homLieDifferential (I := 𝓘(ℝ, Fin nB → ℝ)) (J := Chart G)
            (C.proj.comp Qhat.subtype)).toLinearMap.range =
              a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
          Continuous m ∧
          ContMDiff 𝓘(ℝ, Fin nB → ℝ) (Chart A) ∞ (fun b : Qhat ↦ (logA b).toAdd) ∧
          (let dQ := mfderiv 𝓘(ℝ, Fin nB → ℝ) (Chart G) (C.proj.comp Qhat.subtype) 1
           ∀ (Y : GroupLieAlgebra 𝓘(ℝ, Fin nB → ℝ) Qhat) (hY : dQ Y ∈ a),
             mfderiv 𝓘(ℝ, Fin nB → ℝ) (Chart A) (fun b : Qhat ↦ (logA b).toAdd) 1 Y =
               c₀ ⟨dQ Y, hY⟩) ∧
          c₀.symm = (LieGroups.lieAlgebraModelEquiv (I := Chart A)
            (G := pt ⟶ A.X)).toLinearEquiv.symm.trans eT ∧
          (∀ x : Mhat, m (Subgroup.inclusion (Subgroup.comap_mono
            ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)) x) = x) ∧
          logA.comp (Subgroup.inclusion (Subgroup.comap_mono
            ((compactCartanIntersection_eq θ Q).le.trans inf_le_left))) = 1 ∧
          ∃ hkill : IsKilling ℝ (Tangent G),
            let := hkill
            let : IsTriangularizable ℝ a (Tangent G) := hR.2.2.2.2.1
            let : MulAction (IsKilling.rootSystem a).weylGroup (Model A →ₗ[ℝ] ℂ) :=
              originalComplexInducingParameterAction a c₀
            let roots := originalPseudosphericalPositiveRoots a H c₀
            ∀ L : ComplexifiedPair (IG := 𝓘(ℝ, Ehat)) (IC := 𝓘(ℝ, Fin nK → ℝ)) Khat.subtype,
            HasOriginalPseudosphericalClassBijections
              (Ehat := Ehat) (IsKilling.rootSystem a).weylGroup (Fin nK → ℝ)
              C Q K M (Subgroup.comap_mono ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)) L
              (genuinePseudosphericalCompactRepresentations hR)
              (genuinePseudosphericalCartanRepresentations hR) m logA roots

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- For the original cover and geometric Borel, restriction and compact
occurrence give the canonical bijections of genuine pseudospherical
classes at a fixed normalized infinitesimal character. Outside the
families excluded in corrected Lemma 5.1(1), the central-character maps
on all three sets of classes are bijective.

Blueprint: unitary_shimura.original_pseudospherical_class_bijections
-/
theorem exists_original_pseudospherical_class_bijections
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (Ehat : Type*) (Ghat : Type u) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C) :
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let Qhat := C.preimage Q
    let Khat := C.preimage K
    let Mhat := C.preimage M
    ∃ (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
      (hSplit : IsSplitTorus ℝ (T : Grp (Over S))),
      T ≤ B ∧ borelThetaIntersection θ Q = subgroupSchemePoints G T pt ∧
      HasOriginalPseudosphericalClassBijectionsOnCartan G B T hT hSplit θ Ehat Ghat C := by
  classical
  intro Q K M Qhat Khat Mhat
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) := inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsAlgebraicGroup G.X.left S :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : IsTopologicalGroup (pt ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  have hGobj : Grp.mk (G.X.left.asOver S) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  have hTdata := exists_original_compatible_splitMaximalTorus G hsimple hsplit B hB ϑ hϑ θ hreal hc
  refine Exists.elim hTdata ?_
  intro T hTdata
  rcases hTdata with ⟨hT, hSplit, hTB, hstable⟩
  have hA : borelThetaIntersection θ Q = subgroupSchemePoints G T pt :=
    borelThetaIntersection_geometricBorel_eq_stable_splitTorus
      G T B hT hSplit hB hTB ϑ hϑ θ hreal hc hstable
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : LieAlgebra.IsSimple ℝ (Tangent G) :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hreal hc
  let hkill : IsKilling ℝ (Tangent G) := inferInstance
  let := hkill
  have hData := exists_original_geometric_genuine_inducing_data
    G T B hT hSplit hB hTB ϑ hϑ θ hreal hc hA Ehat Ghat C hC
  change ∃ nA : ℕ, _ at hData
  rcases hData with ⟨nA, nK, nB, cA, cK, cB, hCharts⟩
  let := cA
  let := cK
  let := cB
  rcases hCharts with ⟨hLA, hLK, hLB, hTopology⟩
  let := hLA
  let := hLK
  let := hLB
  rcases hTopology with ⟨hcompact, hconn, hfin, hStructure⟩
  let := hcompact
  let := hconn
  let := hfin
  rcases hStructure with ⟨hcompactBase, _, hK, hBhat, hcomm, a, ha, hs, hsi, hRoots⟩
  let := hcompactBase
  let := ha
  rcases hRoots with ⟨hcartan, hneg, φ, rot, hR, f, hf, hdf, hgenM, hMatrix⟩
  rcases hMatrix with ⟨nR, R, hRs, hRi, hRθ, hInduction⟩
  rcases hInduction with ⟨eT, H, c₀, heT, hH, hreg, hBimage, hcoord, hFactors⟩
  rcases hFactors with ⟨m, logA, hm, hlog, hlogCartan, hret, hlogM, b, k, hb, hk, hprod⟩
  have hBase := center_le_original_compactCartanIntersection G ϑ hϑ θ hreal hc hG B hB
  have hZ : Subgroup.center Ghat ≤ Mhat := by
    rw [center_eq_preimage_center_of_preconnected C]
    exact fun _ hx ↦ hBase hx
  have hClasses := exists_covering_pseudospherical_class_bijections C hC Q θ hs hsi hBhat hK
      a hcartan hneg φ rot hR f hf hdf hgenM hcomm R hRs hRi hRθ H hH hreg hBimage
      c₀ m hm logA hlog hlogCartan hret hlogM b k hb hk hprod
  refine ⟨T, hT, hSplit, hTB, hA, ?_⟩
  unfold HasOriginalPseudosphericalClassBijectionsOnCartan
  refine ⟨nA, nK, nB, cA, cK, cB, hLA, hLK, hLB, hcompact,
    a, ha, hs, hsi, φ, rot, hR, eT, H, c₀, m, logA, heT, hreg, hBimage, hm, hlog, hlogCartan,
    hcoord, hret, hlogM, hkill,
    ?_⟩
  let : IsTriangularizable ℝ a (Tangent G) := hR.2.2.2.2.1
  let : MulAction (IsKilling.rootSystem a).weylGroup (Model A →ₗ[ℝ] ℂ) :=
    originalComplexInducingParameterAction a c₀
  let hMK : Mhat ≤ Khat := Subgroup.comap_mono
    ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)
  let hMB : Mhat ≤ Qhat := Subgroup.comap_mono
    ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
  exact fun L ↦ originalClassBijections_of_normalizedFamily
    (IsKilling.rootSystem a).weylGroup (Fin nK → ℝ) C Q K M hMK L
    (genuinePseudosphericalCompactRepresentations hR) (genuinePseudosphericalCartanRepresentations hR)
    m logA (originalPseudosphericalPositiveRoots a H c₀) hMB hZ hret hlogM (hClasses L)
    (fun hExc ↦ exists_original_central_character_bijection_for_normalizedRootFamily
      G hG B hB ϑ hϑ θ hreal hc C hC.1 hExc hZ a hs hsi hneg φ rot hR)

end Langlands.RealCoveringGroups
