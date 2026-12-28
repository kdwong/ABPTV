import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.ScalarPrincipalSeriesComponents
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.DistinguishedSubquotientComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelKernelProductFactors

/-!
# The original geometric Borel maps with kernel topology and global factors

The original geometric Borel projection supplies finite and positive
Cartan factors. The Cartan involution negates the torus differential image.
The Borel and compact inclusion differentials are therefore complementary,
and the original real group has smooth Borel and compact factors.

The multiplicative notation on the additive torus tangent coordinates
expresses an additive logarithm as a group homomorphism.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-!
## The original spherical principal series from its global factors

The original scalar inducing representation is trivial on the compact Borel
intersection because its elements have square one and the original
logarithm is additive. The original smooth compact realization then gives
the spherical constituent for the original infinitesimal action.
-/

section

open Topology
open scoped Classical Manifold ContDiff LieGroup TensorProduct

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The same original global factors give smooth local finiteness,
one-dimensional whole-compact invariants and the distinguished spherical
constituent of the original normalized family, for every parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedPrincipalSeries_spherical_properties_of_global_factors
    {EG EB EK G A : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (positiveRoots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) positiveRoots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
      Module.finrank ℂ P.toRepresentation.invariants = 1 ∧
      HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ)
        P.toRepresentation (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
          (Representation.trivial ℂ M ℂ) positiveRoots ν) := by
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let δ := Representation.trivial ℂ M ℂ
  let μ := Representation.trivial ℂ K ℂ
  let σ := normalizedInducingRepresentation m logA δ positiveRoots ν
  let C := B.comap K.subtype
  let j := K.subtype.subgroupComap B
  let iC : C →* M := (K.subtype.comp C.subtype).codRestrict M (fun x ↦ by
    rw [hM]
    exact ⟨x.property, x.val.property⟩)
  have hsqC (x : C) : x ^ 2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : M ↦ (y : G)) (hsq (iC x))
  have hres : σ.comp j = μ.comp C.subtype := by
    calc
      σ.comp j = δ.comp (m.comp j) :=
        normalizedInducingRepresentation_comp_of_sq_eq_one m logA δ positiveRoots ν j hsqC
      _ = μ.comp C.subtype := rfl
  have hi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hσ (v : ℂ) : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, ℂ) ∞ (fun y : B ↦ σ y v) :=
    contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB)
      m logA δ positiveRoots ν hm hlog v
  let : Representation.IsIrreducible (μ.comp C.subtype) :=
    irreducible_complex_line (μ.comp C.subtype)
  have hρ := isSmoothLocallyFinite_smoothFiniteCoinduced
    𝓘(ℝ, EG) 𝓘(ℝ, EK) K.subtype B.subtype σ hi
  have hdim := finrank_invariants_smoothFiniteCoinduced_eq_one
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ hres
  have hD := exists_distinguished_smoothFiniteCoinduced
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) σ hi b k hBK hb hk hσ μ
    (fun _ ↦ contMDiff_const) hres
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ positiveRoots ν)
  exact ⟨hρ, hdim, hD⟩

end

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite Topology TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped Classical CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)
local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

attribute [local instance] RealGroupPoints.topologicalGroup

attribute [local instance] originalCompactComponentsAlgClosure

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The same original geometric Borel section, projection, kernel topology
and smooth global factors give the original distinguished spherical family
for every root set and inducing parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_geometricBorel_spherical_principalSeries
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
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
            ∃ H : a, (∀ α : a.root, α.1 H ≠ 0) ∧
              ∃ (s : A ⟶ C) (p : C ⟶ A),
                s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
                let i : (pt ⟶ C.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map B.arrow).app (op pt)).hom
                let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map T.arrow).app (op pt)).hom
                let pR : (pt ⟶ C.X) →* (pt ⟶ A.X) :=
                  ((yonedaGrp.map p).app (op pt)).hom
                let tangentCoordinates :=
                  LieGroups.lieAlgebraModelEquiv (I := Chart A) (G := pt ⟶ A.X)
                ∃ m : Q →* compactCartanIntersection θ Q,
                  ∃ logA : Q →* Multiplicative (Model A),
                    Continuous m ∧ ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model A) ∞ (fun b ↦ (logA b).toAdd) ∧
                    (∀ x : pt ⟶ C.X,
                      (m (i.rangeRestrict x) : pt ⟶ G.X) *
                        j (lieGroupExp (I := Chart A)
                          (tangentCoordinates.symm (logA (i.rangeRestrict x)).toAdd)) =
                            j (pR x)) ∧
                    (∀ b : Q, (b : pt ⟶ G.X) ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) →
                        (m b : pt ⟶ G.X) ∈
                          Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                    (∀ x : pt ⟶ C.X, i x ∈
                      Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                        j (pR x) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X)) ∧
                    ContMDiff 𝓘(ℝ, EB) (Chart G) ∞ Q.subtype ∧
                    (mfderiv 𝓘(ℝ, EB) (Chart G) Q.subtype 1).toLinearMap.range =
                      a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) ∧
                    (∀ x : compactCartanIntersection θ Q, m (Subgroup.inclusion
                      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) x) = x) ∧
                    ContractibleSpace m.ker ∧ SimplyConnectedSpace m.ker ∧
                    LocallyPathConnectedSpace m.ker ∧
              ∃ b : (pt ⟶ G.X) → Q,
                ∃ k : (pt ⟶ G.X) → cartanFixedSubgroup θ,
                  ContMDiff (Chart G) 𝓘(ℝ, EB) ∞ b ∧
                  ContMDiff (Chart G) 𝓘(ℝ, EK) ∞ k ∧
                  (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g ∧ m (b g) = 1 ∧
                    (b g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ∧
                    ((k g : pt ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X) ↔
                      g ∈ Subgroup.connectedComponentOfOne (pt ⟶ G.X))) ∧
                  (∀ x : cartanFixedSubgroup θ, b x = 1 ∧ k x = x) ∧
                  ∀ (positiveRoots : Finset (Model A →ₗ[ℝ] ℝ))
                    (ν : Model A →ₗ[ℝ] ℂ),
                    let P := normalizedPrincipalSeries (Chart G) Q (cartanFixedSubgroup θ)
                      m logA (Representation.trivial ℂ (compactCartanIntersection θ Q) ℂ)
                      positiveRoots ν
                    let : AddCommGroup P.toSubmodule :=
                      Submodule.addCommGroup (R := ℂ) P.toSubmodule
                    IsSmoothLocallyFinite (I := 𝓘(ℝ, EK)) P.toRepresentation ∧
                      Module.finrank ℂ P.toRepresentation.invariants = 1 ∧
                      HasDistinguishedJointTypeSubquotient
                        (Representation.trivial ℂ (cartanFixedSubgroup θ) ℂ)
                        P.toRepresentation
                        (normalizedPrincipalSeriesLieAction (Chart G) Q
                          (cartanFixedSubgroup θ) m logA
                          (Representation.trivial ℂ (compactCartanIntersection θ Q) ℂ)
                          positiveRoots ν) := by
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
      hcomp, hBi, hrange, hret, hcontract, hsim, hlocal, b, k, hbs, hks, hbk, honK⟩ :=
    exists_geometricBorel_smooth_product_factors_with_kernel_topology
      (EB := EB) (EK := EK) B T hB hBclosed
      hT hSplit hTB a ha f φ hf hfn hφ hE hF ϑ hϑ θ hreal hc hA
  obtain ⟨hfinite, hsquare⟩ :=
    compactCartanIntersection_finite_and_sq_eq_one G T hT hSplit θ Q hA
  let : Finite M := hfinite
  refine ⟨H, hreg, s, p, hs, hsp, m, logA, hmc, hlogs, hfactor, hmcomp,
    hcomp, hBi, hrange, hret, hcontract, hsim, hlocal, b, k, hbs, hks,
    hbk, honK, ?_⟩
  intro positiveRoots ν
  exact normalizedPrincipalSeries_spherical_properties_of_global_factors
    (EG := Model G) (EB := EB) (EK := EK) Q K M
    (compactCartanIntersection_eq θ Q) hsquare m logA hmc hlogs
    b k (fun g ↦ (hbk g).1) hbs hks positiveRoots ν

end Langlands.RealCoveringGroups
