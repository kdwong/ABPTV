import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricSphericalData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRootConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootEndpoint

/-!
# Compact root integrals from the original geometric split linear data

The original geometric split maximal torus, algebraic Cartan involution,
compact real form and original Borel intersection supply the actual root
homomorphisms, cocharacters and rotations. Their endpoint membership and
signed finite-Cartan conjugation are derived. The compact integral acts
on the same existing compact inducing carrier for this original family.
Full complex Lie intertwining and parameter reflection remain separate.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti Topology MeasureTheory
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- Original geometric split linear data construct the actual compact
root integral for every original root and every even nonnegative exponent.
The required endpoint and signed conjugation identities are conclusions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_splitLinear_compact_root_integrals
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsGeometricMaximalTorus ℝ ℂ G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B : Subgroup (pt ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G T pt) :
    let A := (T : Grp (Over S))
    let K := cartanFixedSubgroup θ
    let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K),
      let := cK
      ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K,
        let := hLK
        ∃ hcompact : CompactSpace K,
          let := hcompact
          ∃ (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
            (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
            (a : LieSubalgebra ℝ (Tangent G)) (hCartan : a.IsCartanSubalgebra),
            let := hCartan
            ∃ htri : IsTriangularizable ℝ a (Tangent G),
              let := htri
              ∃ (eT : Tangent A ≃ₗ[ℝ] a)
                (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
                (rot : a.root → ℝ → K) (f : a.root → SL₂ →* (pt ⟶ G.X))
                (c : a.root → CocharacterGroup RR A),
                (let j : (pt ⟶ A.X) →* (pt ⟶ G.X) :=
                  ((yonedaGrp.map T.arrow).app (op pt)).hom
                  ∀ X, (eT X : Tangent G) =
                    LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j X) ∧
                (∀ α, IsNormalizedRootHom (IG := Chart G) (IC := 𝓘(ℝ, Fin nK → ℝ))
                  a K.subtype θ hs hi α (φ α)) ∧
                (∀ α, IsNormalizedRootRotation (IG := Chart G)
                  (IK := 𝓘(ℝ, Fin nK → ℝ)) K.subtype (φ α) (rot α)) ∧
                (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) ∧
                (∀ α (X : GroupLieAlgebra I₂ SL₂),
                  mfderiv I₂ (Chart G) (f α) 1 X = φ α (sl2TangentLieEquiv X)) ∧
                (∀ α, mfderiv 𝓘(ℝ, ℝ) (Chart G)
                  (cocharacterRealMap (c α ≫ T.arrow)) (1 : ℝˣ) (1 : ℝ) = φ α sl2H) ∧
                ∀ α : a.root,
                  (rot α Real.pi : pt ⟶ G.X) ∈ compactCartanIntersection θ B ∧
                  (let C := B.comap K.subtype
                    ∀ m : C,
                      (∀ t : ℝ, rot α t * (m : K) = (m : K) * rot α t) ∨
                      (∀ t : ℝ, rot α t * (m : K) = (m : K) * rot α (-t))) ∧
                  ∀ n : ℕ,
                    let C := B.comap K.subtype
                    let P := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, Fin nK → ℝ)
                      (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
                    ∃ Tn : Representation.IntertwiningMap
                        P.toRepresentation P.toRepresentation,
                      (∀ (F : P.toSubmodule) (u : K), (Tn F).val.val u =
                        ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) *
                          F.val.val (rot α t * u)) ∧
                      (∀ v : P.toSubmodule, (∀ u : K, v.val.val u = 1) →
                        Tn v = (∫ t in (0 : ℝ)..Real.pi,
                          (Real.sin t : ℂ) ^ (2 * n)) • v) ∧
                      (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) ≠ 0 := by
  classical
  let A := (T : Grp (Over S))
  let K := cartanFixedSubgroup θ
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : CompleteSpace (Model G) := FiniteDimensional.complete ℝ (Model G)
  let : CompleteSpace (Model A) := FiniteDimensional.complete ℝ (Model A)
  dsimp only
  choose nK cK hLK hcompact hs hi hK a hCartan htri eT
      heT ha hab φ rot f χ coroot hφ hrot hf hdf hχ hχall hdχ hcoroot hdc using
    exists_original_splitLinear_root_data G T θ hT hSplit ϑ hϑ hreal hc B hA
  let := cK
  let := hLK
  let := hcompact
  let := hCartan
  let := htri
  let : HasCentralRadical ℝ (Tangent G) :=
    (exists_original_algebraic_cartan_realization G ϑ hϑ θ hreal hc).1
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hj : ContMDiff (Chart A) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp T.arrow.hom.hom)
  have hja : (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨Y, rfl⟩
      exact (heT Y) ▸ (eT Y).property
    · intro hX
      obtain ⟨Y, hY⟩ := eT.surjective ⟨X, hX⟩
      exact ⟨Y, (heT Y).symm.trans (congrArg Subtype.val hY)⟩
  have hendpoint (α : a.root) :
      (rot α Real.pi : pt ⟶ G.X) ∈ compactCartanIntersection θ B := by
    let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
    let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) :=
      realPointsChartedSpace G.X.left
    let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) :=
      realPoints_lieGroup G.X.left
    change K.subtype (rot α Real.pi) ∈ compactCartanIntersection θ B
    rw [(hrot α).project_pi_eq_map_neg_one hK (f α) (hf α) (hdf α)]
    exact map_neg_one_mem_compactCartanIntersection_of_cocharacter_differential
      G.X.left T (coroot α) θ B hA.symm hs hi (φ α) (hφ α).2.2.2.2.2
        (f α) (hf α) (hdf α) (hdc α)
  let C := B.comap K.subtype
  have hsign (α : a.root) (m : C) :
      (∀ t : ℝ, rot α t * (m : K) = (m : K) * rot α t) ∨
      (∀ t : ℝ, rot α t * (m : K) = (m : K) * rot α (-t)) := by
    have hmθ : θ ((m : K) : pt ⟶ G.X) = ((m : K) : pt ⟶ G.X) := m.val.property
    have hmA : ((m : K) : pt ⟶ G.X) ∈ subgroupSchemePoints G T pt := by
      rw [← hA]
      exact ⟨m.property, ⟨((m : K) : pt ⟶ G.X), m.property, hmθ⟩⟩
    obtain ⟨x, hx⟩ := (mem_subgroupSchemePoints_iff G T pt _).mp hmA
    have hmT (u : pt ⟶ A.X) : Commute ((m : K) : pt ⟶ G.X) (j u) := by
      have h : Commute x u := realPoints_mul_comm A hSplit x u
      have hjx : j x = ((m : K) : pt ⟶ G.X) := hx
      exact (congrArg (fun y ↦ Commute y (j u)) hjx).mp (h.map j)
    exact original_compact_rootRotation_signed_conjugation (Chart G) (Chart A)
      𝓘(ℝ, Fin nK → ℝ) a K.subtype Subtype.val_injective j hj hja
        θ hs hi ha α (φ α) (hφ α) (rot α) (hrot α) (m : K) hmθ hmT
  refine ⟨nK, cK, hLK, hcompact, hs, hi, a, hCartan, htri,
    eT, φ, rot, f, coroot, heT, hφ, hrot, hf, hdf, hdc, ?_⟩
  intro α
  refine ⟨hendpoint α, hsign α, ?_⟩
  intro n
  have hpi : rot α Real.pi ∈ C := by
    change (rot α Real.pi : pt ⟶ G.X) ∈ B
    have h := hendpoint α
    rw [compactCartanIntersection_eq] at h
    exact h.1
  exact exists_compact_evenSineKernel_intertwiner 𝓘(ℝ, Fin nK → ℝ)
    C (rot α) (hrot α).1.continuous (hrot α).2.2.1 hpi (hsign α) n

end Langlands.RealCoveringGroups
