import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorGroupHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import Mathlib.Tactic.Choose
import Lean
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringBorelInfinitesimalCharacter
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Infinitesimal character of the original geometric principal series

The given split maximal torus, geometric Borel and compact real form
determine the original Cartan, positive roots and covering factors. The
opposite Harish-Chandra projection is chosen before the inducing
representation and the parameter. Ordinary enveloping evaluation at the
parameter plus half the positive root sum gives the infinitesimal
character on the full normalized induced space.

`Multiplicative` writes the additive logarithm coordinates
multiplicatively. Tensor products denote extension of scalars.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite Topology LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] principalSeriesLieGroup
attribute [local instance] isCartanSubalgebra_comap_lieEquiv
attribute [local instance] isTriangularizable_comap_lieEquiv
attribute [local instance] isCartanSubalgebra_complexifiedLieSubalgebra

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
private theorem original_character_realGroupHom_contMDiff {A G : Grp (Over S)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (j : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom) := by
  let k := j.hom.hom.left
  let : k.IsOver S := ⟨j.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by change IsMonHom j.hom.hom; infer_instance
  exact contMDiff_realPointsMap A.X.left k


section UniformProjection

local instance uniformProjectionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance uniformProjectionFiniteLie
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem original_covering_character_uniform.{uW}
    {EU ET EG EB Ehat EK U T G Ghat A M₀ Mhat D : Type*}
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [CompleteSpace EU]
    [FiniteDimensional ℝ EU]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [FiniteDimensional ℝ ET]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB]
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [CompleteSpace Ehat]
    [FiniteDimensional ℝ Ehat]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace EU U]
    [LieGroup 𝓘(ℝ, EU) ∞ U]
    [Group T] [TopologicalSpace T] [T2Space T] [ChartedSpace ET T]
    [LieGroup 𝓘(ℝ, ET) ∞ T]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G]
    [LieGroup 𝓘(ℝ, EG) ∞ G] [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ChartedSpace Ehat Ghat]
    [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [Group Mhat] [TopologicalSpace Mhat] [DiscreteTopology Mhat]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (i : U →* G) (hi : IsClosedEmbedding i) (his : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, EG) ∞ i)
    [ChartedSpace EB i.range] [LieGroup 𝓘(ℝ, EB) ∞ i.range]
    (p : U →* T) (hp : ContMDiff 𝓘(ℝ, EU) 𝓘(ℝ, ET) ∞ p)
    (s : T →* U) (hs : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EU) ∞ s)
    (j : T →* G) (hj : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EG) ∞ j)
    (hjinj : Function.Injective j)
    (hsp : p.comp s = MonoidHom.id T) (hsj : i.comp s = j)
    (c : GroupLieAlgebra 𝓘(ℝ, ET) T ≃ₗ[ℝ] A)
    (m₀ : i.range →* M₀) (hm₀ : Continuous m₀) (k : M₀ →* G)
    (log₀ : i.range →* Multiplicative A)
    (hlog₀ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x : i.range ↦ (log₀ x).toAdd))
    (hfactor : ∀ u : U, k (m₀ (i.rangeRestrict u)) *
      j (lieGroupExp (I := 𝓘(ℝ, ET)) (c.symm (log₀ (i.rangeRestrict u)).toAdd)) = j (p u))
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, EG)) (IE := 𝓘(ℝ, Ehat)) C)
    (r : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hr : ∀ X, r X = LieGroups.homLieDifferential
      (I := 𝓘(ℝ, Ehat)) (J := 𝓘(ℝ, EG)) C.proj X)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (eT : GroupLieAlgebra 𝓘(ℝ, ET) T ≃ₗ[ℝ] a)
    (_heT : ∀ X, (eT X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      LieGroups.homLieDifferential (I := 𝓘(ℝ, ET)) (J := 𝓘(ℝ, EG)) j X)
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hQimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      i.range.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.1 H},
          (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (eA : a.comap r.toLieHom ≃ₗ[ℝ] A)
    (hcoords : ∀ X : a.comap r.toLieHom,
      mfderiv 𝓘(ℝ, Ehat) 𝓘(ℝ, EG) C.proj 1
        (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EG) j 1 (c.symm (eA X)))
    (Hhat : a.comap r.toLieHom)
    (hH : r (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) = (H : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (HC : complexifiedLieSubalgebra (a.comap r.toLieHom))
    (hHC : (HC : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      (1 : ℂ) ⊗ₜ[ℝ] (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat))
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRinj : Function.Injective R)
    (K : Subgroup Ghat) [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    [ConnectedSpace K]
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, Ehat) ∞ (K.subtype : K → Ghat))
    (hBK : ∀ g : Ghat, ∃ (b : C.preimage i.range) (k : K), (b : Ghat) * (k : Ghat) = g)
    (mhat : C.preimage i.range →* Mhat) (hmhat : Continuous mhat) :
    let ahat := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra ahat
    let Uhat := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)
    let inclusion := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let positiveLeft := Submodule.span ℂ {u : Uhat |
      ∃ (X : positiveRootSubalgebra h HC) (v : Uhat),
        u = UniversalEnvelopingAlgebra.ι ℂ
          (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) * v}
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (Weight.toLinear ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) α.1).comp
        (c.symm.trans eT).toLinearMap)
    let loghat := log₀.comp (C.proj.subgroupComap i.range)
    ∃ pHC : Subalgebra.center ℂ Uhat →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h,
      (∀ z : Subalgebra.center ℂ Uhat, (z : Uhat) - inclusion (pHC z) ∈ positiveLeft) ∧
      ∀ (W : Type uW) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
        [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
        (δ : Representation ℂ Mhat W) (ν : A →ₗ[ℝ] ℂ),
        let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat) (C.preimage i.range) K
          mhat loghat δ roots ν
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat) (C.preimage i.range) K
          mhat loghat δ roots ν
        let ρ := (1 / 2 : ℝ) •
          (LinearMap.comp (Algebra.linearMap ℝ ℂ) (∑ α ∈ roots, α))
        ∃ «λ» : h →ₗ⁅ℂ⁆ ℂ,
          (∀ (X : ahat) (Z : h),
            (Z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
              (1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) →
            «λ» Z = (ν + ρ) (eA X)) ∧
          ∃ χ : Subalgebra.center ℂ Uhat →ₐ[ℂ] ℂ,
            χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp pHC ∧
            HasInfinitesimalCharacter d χ := by
  intro ahat h Uhat inclusion positiveLeft roots loghat
  let : IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) := r.symm.isKilling
  let : IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) :=
    isKilling_complexification
  have hregHat : ∀ β : ahat.root, β.1 Hhat ≠ 0 :=
    regular_comap_lieEquiv r a H Hhat hH hreg
  have hregC := complexified_cartan_root_regular_of_real ahat Hhat HC hHC hregHat
  obtain ⟨pHC, hcong, huniq⟩ :=
    existsUnique_opposite_harishChandra_projection_positive h HC hregC
  refine ⟨pHC, hcong, ?_⟩
  intro W _ _ _ _ _ δ ν
  obtain ⟨qHC, hq, hfamily⟩ :=
    exists_covering_normalizedPrincipalSeries_character_of_borel_factorization
      (EU := EU) (ET := ET) (EG := EG) (EB := EB) (Ehat := Ehat) (EK := EK)
      (U := U) (T := T) (G := G) (Ghat := Ghat) (A := A)
      (M₀ := M₀) (Mhat := Mhat) (W := W) (D := D)
      i hi his p hp s hs j hj hjinj hsp hsj c m₀ hm₀ k log₀ hlog₀ hfactor
      C hC r hr a eT _heT H hreg hQimage eA hcoords Hhat hH HC hHC
      R hR hRinj K hK hBK mhat hmhat δ
  have heq : qHC = pHC := huniq qHC hq
  have hresult := hfamily ν
  rwa [heq] at hresult

end UniformProjection

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- For the given split maximal torus and its Borel intersection, construct
the actual covering Cartan, retraction and logarithm. One opposite
Harish-Chandra projection gives the infinitesimal character of the whole
normalized principal series for every inducing representation and parameter.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_original_geometric_principalSeries_infinitesimal_character.{uW}
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] (hG : IsGeometricallyAlmostSimple ℝ ℂ G)
    (T B : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hB : IsGeometricBorelSubgroup ℝ ℂ G B) (hTB : T ≤ B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B pt) =
      subgroupSchemePoints G T pt)
    (Ehat Ghat : Type*) [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat]
    [CompleteSpace Ehat] [FiniteDimensional ℝ Ehat]
    [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat] [ConnectedSpace Ghat]
    [ChartedSpace Ehat Ghat] [LieGroup 𝓘(ℝ, Ehat) ∞ Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) Ghat)
    (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, Ehat)) (IG := Chart G) C) :
    let : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) := by
      change FiniteDimensional ℝ Ehat
      infer_instance
    let A := (T : Grp (Over S))
    let Balg := (B : Grp (Over S))
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let M := compactCartanIntersection θ Q
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∃ (nK nB : ℕ) (cK : ChartedSpace (Fin nK → ℝ) (C.preimage K))
      (cB : ChartedSpace (Fin nB → ℝ) (C.preimage Q)),
      let := cK
      let := cB
      ∃ (hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage K))
        (hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ (C.preimage Q)),
        let := hLK
        let := hLB
        ∃ (a : LieSubalgebra ℝ (Tangent G)) (ha : a.IsCartanSubalgebra)
          (htri : IsTriangularizable ℝ a (Tangent G)),
          let := ha
          let := htri
          ∃ (eT : Tangent A ≃ₗ[ℝ] a) (H : a),
            (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                ((yonedaGrp.map T.arrow).app (op pt)).hom
              ∀ X, (eT X : Tangent G) =
                LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
            (∀ α : a.root, α.1 H ≠ 0) ∧
            ∃ (s : A ⟶ Balg) (p : Balg ⟶ A),
              s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
              ∃ (m₀ : Q →* M) (log₀ : Q →* Multiplicative (Model A)),
                Continuous m₀ ∧
                (let i : (pt ⟶ Balg.X) →* (pt ⟶ G.X) :=
                    ((yonedaGrp.map B.arrow).app (op pt)).hom
                  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                    ((yonedaGrp.map T.arrow).app (op pt)).hom
                  let cT : Tangent A ≃ₗ[ℝ] Model A :=
                    LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                  ∀ x : pt ⟶ Balg.X,
                    (m₀ (i.rangeRestrict x) : pt ⟶ G.X) *
                      j (lieGroupExp (I := Chart A)
                        (cT.symm (log₀ (i.rangeRestrict x)).toAdd)) = j (x ≫ p.hom.hom)) ∧
                ∃ mhat : C.preimage Q →* C.preimage M,
                  Continuous mhat ∧
                  (∀ x, C.proj.subgroupComap M (mhat x) = m₀ (C.proj.subgroupComap Q x)) ∧
                  let loghat := log₀.comp (C.proj.subgroupComap Q)
                  ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, Model A) ∞
                    (fun x : C.preimage Q ↦ (loghat x).toAdd) ∧
                  let dq := LieGroups.homLieHom (I := 𝓘(ℝ, Ehat))
                    (J := Chart G) C.proj hC.2
                  let ahat := a.comap dq
                  let h := complexifiedLieSubalgebra ahat
                  ∃ (eA : ahat ≃ₗ[ℝ] Model A) (hCartan : h.IsCartanSubalgebra),
                    let := hCartan
                    ∃ (Hhat : ahat) (HC : h),
                      (∀ X : ahat, dq (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
                        (eT ((LieGroups.lieAlgebraModelEquiv
                          (I := Chart A) (G := pt ⟶ A.X)).symm (eA X)) : Tangent G)) ∧
                      dq (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) = (H : Tangent G) ∧
                      (HC : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
                        1 ⊗ₜ[ℝ] (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) ∧
                      (∀ β : h.root, (β.1 HC).re ≠ 0) ∧
                      let cT : Tangent A ≃ₗ[ℝ] Model A := LieGroups.lieAlgebraModelEquiv
                        (I := Chart A) (G := pt ⟶ A.X)
                      let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
                        (fun α ↦ (Weight.toLinear ℝ a (Tangent G) α.1).comp
                          (cT.symm.trans eT).toLinearMap)
                      let Uhat := UniversalEnvelopingAlgebra ℂ
                        (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat)
                      let inclusion := UniversalEnvelopingAlgebra.lift ℂ
                        ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
                      let positiveLeft := Submodule.span ℂ {u : Uhat |
                        ∃ (X : positiveRootSubalgebra h HC) (v : Uhat),
                          u = UniversalEnvelopingAlgebra.ι ℂ
                            (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) * v}
                      ∃ pHC : Subalgebra.center ℂ Uhat →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h,
                        (∀ z : Subalgebra.center ℂ Uhat,
                          (z : Uhat) - inclusion (pHC z) ∈ positiveLeft) ∧
                        ∀ (W : Type uW) [NormedAddCommGroup W] [NormedSpace ℝ W]
                          [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
                          (δ : Representation ℂ (C.preimage M) W) (ν : Model A →ₗ[ℝ] ℂ),
                          let P := normalizedPrincipalSeries 𝓘(ℝ, Ehat)
                            (C.preimage Q) (C.preimage K) mhat loghat δ roots ν
                          let : AddCommGroup P.toSubmodule :=
                            Submodule.addCommGroup (R := ℂ) P.toSubmodule
                          let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, Ehat)
                            (C.preimage Q) (C.preimage K) mhat loghat δ roots ν
                          let ρ := (1 / 2 : ℝ) •
                            (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
                          ∃ «λ» : h →ₗ⁅ℂ⁆ ℂ,
                            (∀ (X : ahat) (Z : h),
                              (Z : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
                                1 ⊗ₜ[ℝ] (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) →
                              «λ» Z = (ν + ρ) (eA X)) ∧
                            ∃ χ : Subalgebra.center ℂ Uhat →ₐ[ℂ] ℂ,
                              χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp pHC ∧
                              HasInfinitesimalCharacter d χ := by
  classical
  intro hfiniteLie A Balg Q K M
  let : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) := hfiniteLie
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  have hBclosed := isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine Balg.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let hBalgSmooth : Smooth Balg.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : GeometricallyConnected Balg.X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G B hB).2
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, Ehat) ∞
  let : LieAlgebra.IsSimple ℝ (Tangent G) :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hG ϑ hϑ θ hreal hc
  let : IsKilling ℝ (Tangent G) := inferInstance
  choose nK cK hLK hcompact hs hi hK a hCartan htri eT
      heT ha hab φ rot f χ coroot hφ hrot hf hdf hχ hχall hdχ
      hcoroot hdc using
    exists_original_splitLinear_root_data G T θ hT hSplit ϑ hϑ hreal hc Q hA
  let := cK
  let := hLK
  let := hcompact
  let := hCartan
  let := htri
  let : IsTopologicalGroup (pt ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let i : (pt ⟶ Balg.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  have hii : IsClosedEmbedding i :=
    isClosedEmbedding_realPoints_closedImmersion B.arrow.hom.hom
  let cB : ChartedSpace (Model Balg) Q :=
    embeddedImageChartedSpace (V := Model Balg) i hii.toIsEmbedding
  let hLB : LieGroup 𝓘(ℝ, Model Balg) ∞ Q :=
    embeddedImage_lieGroup (V := Model Balg) i hii.toIsEmbedding
  let := cB
  let := hLB
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hrange : (LieGroups.homLieDifferential
      (I := Chart A) (J := Chart G) j).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heT Y) ▸ (eT Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Y, (heT Y).symm.trans (congrArg Subtype.val hY)⟩
  have hfn (α : a.root) : f α ≠ 1 := by
    intro hz
    apply (hφ α).2.1
    apply LieHom.ext
    intro Y
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
    have hd := hdf α X
    rw [hz] at hd
    change mfderiv I₂ (Chart G) (fun _ : SL₂ ↦ (1 : pt ⟶ G.X)) 1 X = _ at hd
    rw [mfderiv_const] at hd
    exact hd.symm
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    mem_rootSpace_sl2F_of_involution a (mulAutDifferential θ hs hi) ha (α.1 : a → ℝ)
      (φ α) (hφ α).2.2.2.1 (hφ α).2.2.2.2.2
  let : HasCentralRadical ℝ (Tangent G) :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  choose H hreg s p hsB hsp m log₀ hmc hlogs hfactor hmcomp
      hcomp hBi hQimage hret hcontract hsim hlocal b k
      hbs hks hbk honK using
    exists_geometricBorel_smooth_product_factors_with_kernel_topology
      (EB := Model Balg) (EK := Fin nK → ℝ) B T hB hBclosed hT.1 hSplit hTB
      a hrange f φ hf hfn (fun α X ↦ hdf α X) hE hF ϑ hϑ θ hreal hc hA
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ Q hA
  let : Finite M := hfinite
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let : SimplyConnectedSpace m.ker := hsim
  let : LocallyPathConnectedSpace m.ker := hlocal
  have hM : M = Q ⊓ K := compactCartanIntersection_eq θ Q
  have hlogM := monoidHom_comp_inclusion_eq_one_of_sq_eq_one
    (G := (pt ⟶ G.X)) (V := Model A) Q M
    (hM.le.trans inf_le_left) hsquare log₀
  choose mhat hmhat hfix hcomm bhat khat hbhat hkhat hprod _ using
    exists_covering_distinguishedPrincipalSeries_of_cartan_factors.{_, _, _, _, _, _, _, uW}
      C hC Q K M hM
      m log₀ hmc hlogs hret hlogM b k (fun g ↦ (hbk g).1) hbs hks
      (fun g ↦ (hbk g).2.1)
  let cQhat := coverPreimageChartedSpace (V := Model Balg) C Q hC.1
  let cKhat := coverPreimageChartedSpace (V := Fin nK → ℝ) C K hC.1
  let := cQhat
  let := cKhat
  let hLQhat : LieGroup 𝓘(ℝ, Model Balg) ∞ (C.preimage Q) :=
    coverPreimage_lieGroup (V := Model Balg) C Q hC.1
  let hLKhat : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage K) :=
    coverPreimage_lieGroup (V := Fin nK → ℝ) C K hC.1
  let := hLQhat
  let := hLKhat
  let : Finite C.proj.ker := proj_ker_finite C
  let : Finite (C.preimage M) := finite_comap_of_finite_ker C.proj M
  let : DiscreteTopology (C.preimage M) := Finite.instDiscreteTopology
  let : ConnectedSpace (C.preimage K) :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm
      G ϑ hϑ θ hreal hc C hC.1
  have hKi : ContMDiff 𝓘(ℝ, Fin nK → ℝ) 𝓘(ℝ, Ehat) ∞
      ((C.preimage K).subtype : C.preimage K → Ghat) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (C.preimage K).subtype continuous_subtype_val
  have hBK : ∀ g : Ghat, ∃ (b : C.preimage Q) (k : C.preimage K),
      (b : Ghat) * (k : Ghat) = g := fun g ↦ ⟨bhat g, khat g, hprod g⟩
  let loghat := log₀.comp (C.proj.subgroupComap Q)
  have hloghat : ContMDiff 𝓘(ℝ, Model Balg) 𝓘(ℝ, Model A) ∞
      (fun x : C.preimage Q ↦ (loghat x).toAdd) := hlogs.comp
        (coverPreimage_proj_isLocalDiffeomorph (V := Model Balg) C Q hC.1).contMDiff
  let dq := LieGroups.homLieHom (I := 𝓘(ℝ, Ehat)) (J := Chart G) C.proj hC.2
  have hdq : Function.Bijective dq :=
    ((hC.isLocalDiffeomorph (1 : Ghat)).mfderivToContinuousLinearEquiv (by simp)).bijective
  let r := LieEquiv.ofBijective dq hdq
  let ahat := a.comap dq
  have hmap : ahat.map r.toLieHom = a := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩; exact hY
    · intro hX
      refine ⟨r.symm X, ?_, r.apply_symm_apply X⟩
      change r (r.symm X) ∈ a
      simpa only [r.apply_symm_apply] using hX
  let e : ahat ≃ₗ⁅ℝ⁆ a := r.ofSubalgebras ahat a hmap
  let cT : Tangent A ≃ₗ[ℝ] Model A :=
    LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
  let eA : ahat ≃ₗ[ℝ] Model A := e.toLinearEquiv.trans (eT.symm.trans cT)
  have heA (X : ahat) : dq (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      (eT (cT.symm (eA X)) : Tangent G) := by
    change r (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      (eT (cT.symm (cT (eT.symm (e X)))) : Tangent G)
    rw [cT.symm_apply_apply, eT.apply_symm_apply]
    rfl
  let Hhat : ahat := e.symm H
  have hH : dq (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) = (H : Tangent G) :=
    congrArg Subtype.val (e.apply_symm_apply H)
  let : ahat.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
  let : IsTriangularizable ℝ ahat (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) :=
    isTriangularizable_comap_lieEquiv r a
  let : IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) := r.symm.isKilling
  let : IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) :=
    isKilling_complexification
  let h := complexifiedLieSubalgebra ahat
  let hcCartan : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra ahat
  let := hcCartan
  have hHCmem : (1 : ℂ) ⊗ₜ[ℝ] (Hhat : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) ∈ h :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] Hhat, rfl⟩
  let HC : h := ⟨_, hHCmem⟩
  have hregC : ∀ β : h.root, (β.1 HC).re ≠ 0 :=
    complexified_cartan_root_regular_of_real ahat Hhat HC rfl
      (regular_comap_lieEquiv r a H Hhat hH hreg)
  let pR : (pt ⟶ Balg.X) →* (pt ⟶ A.X) := ((yonedaGrp.map p).app (op pt)).hom
  let sR : (pt ⟶ A.X) →* (pt ⟶ Balg.X) := ((yonedaGrp.map s).app (op pt)).hom
  have his := original_character_realGroupHom_contMDiff B.arrow
  have hjs := original_character_realGroupHom_contMDiff T.arrow
  have hps := original_character_realGroupHom_contMDiff p
  have hss := original_character_realGroupHom_contMDiff s
  have hji : Function.Injective j := subgroupSchemePoints_injective G T pt
  have hpsR : pR.comp sR = MonoidHom.id (pt ⟶ A.X) := by
    apply MonoidHom.ext; intro t
    change (t ≫ s.hom.hom) ≫ p.hom.hom = t
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp, Grp.id_hom_hom, Category.comp_id]
  have hsjR : i.comp sR = j := by
    apply MonoidHom.ext; intro t
    change (t ≫ s.hom.hom) ≫ B.arrow.hom.hom = t ≫ T.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hsB]
  have hcoords (X : ahat) : mfderiv 𝓘(ℝ, Ehat) (Chart G) C.proj 1
      (X : GroupLieAlgebra 𝓘(ℝ, Ehat) Ghat) =
      mfderiv (Chart A) (Chart G) j 1 (cT.symm (eA X)) :=
    (heA X).trans (heT (cT.symm (eA X)))
  choose n fGL hfGL using exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let fGL' : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ n := fGL
  let : IsClosedImmersion fGL'.hom.hom.left := hfGL
  let D := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace D := FiniteDimensional.complete ℝ D
  let R : (pt ⟶ G.X) →* Dˣ := generalLinearRealPointHom G.X.left n fGL'
  have hRs : ContMDiff (Chart G) 𝓘(ℝ, D) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom G.X.left n fGL')
  have hRinj : Function.Injective R := injective_generalLinearRealPointHom G.X.left n fGL'
  refine ⟨nK, realPointsDimension Balg.X.left, cKhat, cQhat, hLKhat, hLQhat, a, hCartan, htri,
    eT, H, heT, hreg, s, p, hsB, hsp, m, log₀, hmc, hfactor,
    mhat, hmhat, hcomm, hloghat, eA, hcCartan, Hhat, HC,
    heA, hH, rfl, hregC, ?_⟩
  set_option backward.isDefEq.respectTransparency true in
    let hTypes :=
      @original_covering_character_uniform.{uW}
        (Model Balg) (Model A) (Model G) (Model Balg) Ehat (Fin nK → ℝ)
        (pt ⟶ Balg.X) (pt ⟶ A.X) (pt ⟶ G.X) Ghat (Model A) M
        (C.preimage M) D
    let hStructures1 := @hTypes
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    let hStructures2 := @hStructures1
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    let hStructures3 := @hStructures2
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    let hStructures4 := @hStructures3
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    let hStructures5 := @hStructures4
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    let hBorelCharts := @hStructures5 i hii his cB hLB
    let hFactors := @hBorelCharts pR hps sR hss j hjs hji hpsR hsjR
      cT m hmc M.subtype log₀ hlogs hfactor
    let hCovering := @hFactors C hC r (fun _ ↦ rfl) a hCartan htri
      eT heT H hreg hQimage
    let hCoordinates := @hCovering eA hcoords Hhat hH HC rfl R hRs hRinj
    let hCompact := @hCoordinates (C.preimage K) cKhat hLKhat inferInstance hKi hBK
    let hRetraction := @hCompact mhat
    let hUniform := @hRetraction hmhat
    run_tac Lean.Elab.Tactic.withMainContext do
      let proof ← Lean.Meta.getLocalDeclFromUserName `hUniform
      Lean.Elab.Tactic.closeMainGoal `exact proof.toExpr

end Langlands.RealCoveringGroups
