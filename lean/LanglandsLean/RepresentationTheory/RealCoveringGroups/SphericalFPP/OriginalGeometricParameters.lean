import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelLogarithmDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsSmoothMatrixRepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.DerivedCartanParameter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAmbientBorelLogarithm
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothComplexifiedDerivedAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityPrincipalSeries

/-! # The split Cartan, the prescribed Borel, and spherical Frobenius reciprocity -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Representation MeasureTheory Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

scoped[OriginalSplitReal] attribute [instance]
  Langlands.RealCoveringGroups.originalCompactComponentsOver
  Langlands.RealCoveringGroups.originalCompactComponentsGrpObj
  Langlands.RealCoveringGroups.originalCompactComponentsSmooth
  Langlands.RealCoveringGroups.originalCompactComponentsTopology
  Langlands.RealCoveringGroups.originalCompactComponentsCharted
  Langlands.RealCoveringGroups.originalCompactComponentsLieGroup
  Langlands.RealCoveringGroups.originalCompactComponentsRegularity
  Langlands.RealCoveringGroups.originalCompactComponentsT2
  Langlands.RealCoveringGroups.originalCompactComponentsFinite
  Langlands.RealCoveringGroups.originalCompactComponentsAlgClosure

open scoped OriginalSplitReal

scoped[OriginalSplitReal] notation "S" => Spec (CommRingCat.of ℝ)
scoped[OriginalSplitReal] notation "pt" => specOver ℝ ℝ
scoped[OriginalSplitReal] notation "Model" G:arg => (Fin (Langlands.RealCoveringGroups.realPointsDimension (Over.left (Grp.X G))) → ℝ)
scoped[OriginalSplitReal] notation "Chart" G:arg => 𝓘(ℝ, Model G)
scoped[OriginalSplitReal] notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)


variable (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] (T B : Subobject G)
  [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
  (θ : MulAut (pt ⟶ G.X)) (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
  (Y : a) (cA : a ≃ₗ[ℝ] Model (T : Grp (Over S)))
  (m : subgroupSchemePoints G B pt →*
    ↥(subgroupSchemePoints G B pt ⊓ cartanFixedSubgroup θ))
  (logA : subgroupSchemePoints G B pt →* Multiplicative (Model (T : Grp (Over S))))
  (h : IsOriginalGeometricBorelFactorization G T B θ a Y cA m logA)

include h

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the prescribed original torus has precisely the
prescribed Cartan as its image. -/
theorem original_geometric_torus_tangent_range :
    let A := (T : Grp (Over S))
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
    (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range =
      a.toSubmodule := by
  intro A j
  obtain ⟨_, _, _, hcoord, _⟩ := h.torusProjection
  exact torus_range_of_cartan_coordinates a _ (LieGroups.lieAlgebraModelEquiv
    (I := Chart A) (G := pt ⟶ A.X)).toLinearEquiv cA hcoord

local notation "SL₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The normalized roots and actual integrated rank-one groups are
constructed for the prescribed original Cartan. The same construction supplies triangularity. -/
theorem exists_original_geometric_normalized_roots
    : IsTriangularizable ℝ a (Tangent G) ∧
    (let K := cartanFixedSubgroup θ
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K), letI := cK
    ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K, letI := hLK
    ∃ hcompact : CompactSpace K, letI := hcompact
    ∃ (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      ContMDiff 𝓘(ℝ, Fin nK → ℝ) (Chart G) ∞ K.subtype ∧
      (∀ X : a, mulAutDifferential θ hs hi (X : Tangent G) = -(X : Tangent G)) ∧
      ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
        (rot : a.root → ℝ → K) (Φ : a.root → SL₂ →* (pt ⟶ G.X)),
        (∀ α, IsNormalizedRootHom (IG := Chart G) (IC := 𝓘(ℝ, Fin nK → ℝ))
          a K.subtype θ hs hi α (φ α)) ∧
        (∀ α, IsNormalizedRootRotation (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ))
          K.subtype (φ α) (rot α)) ∧
        (∀ α, ContMDiff I₂ (Chart G) ∞ (Φ α)) ∧
        (∀ α (X : GroupLieAlgebra I₂ SL₂),
          mfderiv I₂ (Chart G) (Φ α) 1 X = φ α (sl2TangentLieEquiv X)) ∧
        ∃ (n : ℕ) (R : (pt ⟶ G.X) →* (Matrix (Fin n) (Fin n) ℝ)ˣ),
          ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R ∧
          Function.Injective R) := by
  obtain ⟨τ, hτ, hreal, hc⟩ := h.involution
  obtain ⟨nK, cK, hLK, hcompact, hs, hi, hK, a', ha', htri', eT, heT, hneg, _,
      φ, rot, Φ, _, _, hφ, hrot, hΦ, hdΦ, _⟩ :=
    exists_original_splitLinear_root_data G T θ h.maximalTorus h.splitTorus
      τ hτ hreal hc (subgroupSchemePoints G B pt) h.cartanIntersection
  let A := (T : Grp (Over S))
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hrange' :
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) j).toLinearMap.range =
        a'.toSubmodule :=
    torus_range_of_cartan_coordinates a' _ eT (LinearEquiv.refl ℝ a') heT
  have haa : a' = a := LieSubalgebra.toSubmodule_injective
    (hrange'.symm.trans (original_geometric_torus_tangent_range G T B θ a Y cA m logA h))
  subst a'
  obtain ⟨n, R, hRi, hR⟩ := exists_faithful_smooth_realMatrixRepresentation G
  exact ⟨htri', nK, cK, hLK, hcompact, hs, hi, hK, hneg,
    φ, rot, Φ, hφ, hrot, hΦ, hdΦ, n, R, hR, hRi⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original compact real form makes the actual tangent Lie algebra
reductive; this is not an additional Lie-algebra hypothesis. -/
theorem original_geometric_borel_hasCentralRadical :
    HasCentralRadical ℝ (Tangent G) := by
  let : Smooth (G.X.left ↘ S) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ S) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨τ, hτ, hreal, hc⟩ := h.involution
  obtain ⟨_, _, _, _, hred⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G τ hτ θ hreal hc
  exact hred

/-- The prescribed torus splits the adjoint action. -/
theorem original_geometric_borel_isTriangularizable : IsTriangularizable ℝ a (Tangent G) :=
  (exists_original_geometric_normalized_roots G T B θ a Y cA m logA h).1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The actual compact inducing subgroup fixes the complexified derived
Cartan, since its elements lie in the prescribed commutative torus. -/
theorem original_geometric_borel_fixes_derived_cartan :
    let Q := subgroupSchemePoints G B pt
    let K := cartanFixedSubgroup θ
    let D := derivedSeries ℝ (Tangent G) 1
    let aD := a.comap D.incl
    ∀ (x : ↥(Q ⊓ K)) (Z : complexifiedLieSubalgebra aD),
      complexifiedDerivedAdjoint (I := Chart G) K.subtype
        (Subgroup.inclusion (inf_le_right : Q ⊓ K ≤ K) x) (Z : ℂ ⊗[ℝ] D) =
          (Z : ℂ ⊗[ℝ] D) := by
  intro Q K D aD x Z
  let A := (T : Grp (Over S))
  let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  have hj : ContMDiff (Chart A) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_realPoints_postcomp T.arrow.hom.hom)
  have hrange := original_geometric_torus_tangent_range G T B θ a Y cA m logA h
  have hxM : (x : pt ⟶ G.X) ∈ compactCartanIntersection θ Q :=
    (compactCartanIntersection_eq θ Q).symm ▸ x.property
  have hxT : (x : pt ⟶ G.X) ∈ subgroupSchemePoints G T pt :=
    h.cartanIntersection ▸ hxM.1
  obtain ⟨t₀, ht₀⟩ := hxT
  let t : pt ⟶ A.X := t₀
  have ht : j t = (x : pt ⟶ G.X) := ht₀
  have hcomm (u : pt ⟶ A.X) :
      K.subtype (Subgroup.inclusion (inf_le_right : Q ⊓ K ≤ K) x) * j u =
        j u * K.subtype (Subgroup.inclusion (inf_le_right : Q ⊓ K ≤ K) x) := by
    change (x : pt ⟶ G.X) * j u = j u * (x : pt ⟶ G.X)
    rw [← ht]
    calc
      j t * j u = j (t * u) := (j.map_mul t u).symm
      _ = j (u * t) := congrArg j (h.splitTorus.points_mul_comm t u)
      _ = j u * j t := j.map_mul u t
  exact complexifiedDerivedAdjoint_fixes_cartan_of_centralizes
    (Chart A) j hj a hrange K.subtype
      (Subgroup.inclusion (inf_le_right : Q ⊓ K ≤ K) x) hcomm Z

local notation "Q" => subgroupSchemePoints G B pt
local notation "K" => cartanFixedSubgroup θ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Smooth Borel and compact factors with the prescribed torus logarithm. -/
theorem exists_original_geometric_iwasawa :
    ∃ (nK : ℕ) (cK : ChartedSpace (Fin nK → ℝ) K), letI := cK
    ∃ hLK : LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ K, letI := hLK
    ∃ hcompact : CompactSpace K, letI := hcompact
    ∃ (nB : ℕ) (cB : ChartedSpace (Fin nB → ℝ) Q), letI := cB
    ∃ hLB : LieGroup 𝓘(ℝ, Fin nB → ℝ) ∞ Q, letI := hLB
    ∃ hfinite : Finite ↥(Q ⊓ K), letI := hfinite
    ∃ m' : Q →* ↥(Q ⊓ K),
      Continuous m' ∧
      m'.comp (Subgroup.inclusion (inf_le_left : Q ⊓ K ≤ Q)) =
        MonoidHom.id ↥(Q ⊓ K) ∧
      logA.comp (Subgroup.inclusion (inf_le_left : Q ⊓ K ≤ Q)) = 1 ∧
      ContMDiff 𝓘(ℝ, Fin nB → ℝ) 𝓘(ℝ, Model (T : Grp (Over S))) ∞
        (fun x ↦ (logA x).toAdd) ∧
      ContMDiff 𝓘(ℝ, Fin nK → ℝ) (Chart G) ∞ (cartanFixedSubgroup θ).subtype ∧
      ∃ (b : (pt ⟶ G.X) → Q) (k : (pt ⟶ G.X) → K),
        (∀ g, (b g : pt ⟶ G.X) * (k g : pt ⟶ G.X) = g) ∧
        ContMDiff (Chart G) 𝓘(ℝ, Fin nB → ℝ) ∞ b ∧
        ContMDiff (Chart G) 𝓘(ℝ, Fin nK → ℝ) ∞ k := by
  classical
  obtain ⟨τ, hτ, hreal, hc⟩ := h.involution
  obtain ⟨nK, cK, hLK, hcompact, hs, hi, hK, hneg,
      φ, rot, Φ, hφ, hrot, hΦ, hdΦ, nR, R, hR, hRi⟩ :=
    (exists_original_geometric_normalized_roots G T B θ a Y cA m logA h).2
  let := cK
  let := hLK
  let := hcompact
  have hBclosed := isClosedSubgroupScheme_of_geometricBorel G B h.borel
  let : Smooth (B : Grp (Over S)).X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G B h.borel).1
  let : GeometricallyConnected (B : Grp (Over S)).X.hom :=
    (smooth_geometricallyConnected_of_geometricBorel G B h.borel).2
  obtain ⟨nB, cB, hLB, hBs, hBi⟩ :=
    exists_lieGroup_subgroupSchemeRealPoints G B hBclosed inferInstance
  let := cB
  let := hLB
  let := original_geometric_borel_hasCentralRadical G T B θ a Y cA m logA h
  let := original_geometric_borel_isTriangularizable G T B θ a Y cA m logA h
  have hrange := original_geometric_torus_tangent_range G T B θ a Y cA m logA h
  have hfn (α : a.root) : Φ α ≠ 1 := by
    intro hz
    apply (hφ α).2.1
    apply LieHom.ext
    intro Z
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Z
    have hd := hdΦ α X
    rw [hz] at hd
    change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G)
      (fun _ : RealCoveringGroup.RealSL 2 ↦ (1 : pt ⟶ G.X)) 1 X = _ at hd
    rw [mfderiv_const] at hd
    exact hd.symm
  have hE (α : a.root) : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ α).2.2.2.1
  have hF (α : a.root) : φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)) :=
    mem_rootSpace_sl2F_of_involution a (mulAutDifferential θ hs hi) hneg (α.1 : a → ℝ)
      (φ α) (hφ α).2.2.2.1 (hφ α).2.2.2.2.2
  obtain ⟨m₀, log₀, hm₀, hlog₀, hmcomp, hret, b, k, hb, hk, hBK, honK⟩ :=
    exists_geometricBorel_smooth_product_factors_with_cartan_retraction
      (EB := Fin nB → ℝ) (EK := Fin nK → ℝ)
      B T h.borel hBclosed h.maximalTorus.1 h.splitTorus h.torus_le_borel
      a hrange Φ φ hΦ hfn (fun α X ↦ hdΦ α X) hE hF
      τ hτ θ hreal hc h.cartanIntersection
  have hfinite := (compactCartanIntersection_finite_and_sq_eq_one
    G T h.maximalTorus.1 h.splitTorus θ Q h.cartanIntersection).1
  let M := compactCartanIntersection θ Q
  let : Finite M := hfinite
  let eM := MulEquiv.subgroupCongr (compactCartanIntersection_eq θ Q)
  let : Finite ↥(Q ⊓ K) := Finite.of_equiv M eM.toEquiv
  let : DiscreteTopology ↥(Q ⊓ K) := inferInstance
  let m' : Q →* ↥(Q ⊓ K) := eM.toMonoidHom.comp m₀
  have hm' : Continuous m' := (continuous_subtype_val.comp hm₀).subtype_mk _
  have hret' : m'.comp (Subgroup.inclusion (inf_le_left : Q ⊓ K ≤ Q)) =
      MonoidHom.id ↥(Q ⊓ K) := by
    apply MonoidHom.ext
    intro x
    have hx := congrArg eM (hret (eM.symm x))
    change eM (m₀ (Subgroup.inclusion
      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left) (eM.symm x))) = x
    exact hx.trans (eM.apply_symm_apply x)
  have hlogM : logA.comp (Subgroup.inclusion (inf_le_left : Q ⊓ K ≤ Q)) = 1 := by
    apply MonoidHom.ext
    intro x
    exact originalBorel_logarithm_eq_one_on_finite inf_le_left logA x
  obtain ⟨s, p, hBimage, hcA, hsB', hsp', hfactor⟩ := h.torusProjection
  let mOld : Q →* M := eM.symm.toMonoidHom.comp m
  have hlogs := geometricBorel_logarithm_smooth_of_factorization
    B T (isClosedSubgroupScheme_of_geometricBorel G B h.borel) h.maximalTorus.1
    h.splitTorus θ h.cartanIntersection (EB := Fin nB → ℝ) p mOld logA hfactor
  exact ⟨nK, cK, hLK, hcompact, nB, cB, hLB, inferInstance,
    m', hm', hret', hlogM, hlogs, hK, b, k, (fun g ↦ (hBK g).1), hb, hk⟩

namespace OriginalSpherical

omit h
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "δ" => Representation.trivial ℂ ↥(Q ⊓ K) ℂ

/-- The real Cartan parameter in the original torus differential coordinates. -/
def parameter (ν : Dual ℝ a) : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap.comp (ν.comp cA.symm.toLinearMap)

/-- The positive restricted roots in the original inducing coordinates. -/
def positiveRoots : Finset (Model (T : Grp (Over S)) →ₗ[ℝ] ℝ) := by
  classical
  exact (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 Y)).image
    (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp cA.symm.toLinearMap)

local notation "ρ" => complexifiedDerivedAdjoint (I := Chart G) (cartanFixedSubgroup θ).subtype
local notation "PS(" ν ")" => normalizedPrincipalSeries (Chart G) Q K m logA δ
  (positiveRoots G T a Y cA) ν

local instance multiplicityPrincipalAdd (ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ) :
    AddCommGroup PS(ν).toSubmodule := Submodule.addCommGroup (R := ℂ) _

/-- The original finite multiplicity for the actual derived adjoint action. -/
abbrev multiplicity := CompactMultiplicity Q K δ ρ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1600000 in
include h in
/-- Frobenius reciprocity for the actual derived adjoint representation
in the original normalized spherical principal series. The map is the
original evaluation at the identity. -/
theorem exists_frobenius_identification :
    ∃ E : ∀ ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ,
      (ρ).IntertwiningMap PS(ν).toRepresentation ≃ₗ[ℂ] multiplicity G B θ,
      ∀ ν f v, E ν f v = (f v).val.val (1 : pt ⟶ G.X) := by
  obtain ⟨nK, cK, hLK, hcompact, nB, cB, hLB, hfinite, m', hm, hret,
      hlogM, hlogs, hK, b, k, hBK, hb, hk⟩ := exists_original_geometric_iwasawa G T B θ a Y cA m logA h
  let := cK
  let := hLK
  let := hcompact
  let := cB
  let := hLB
  let := hfinite
  let : DiscreteTopology ↥(Q ⊓ K) := inferInstance
  have hRho := isSmoothFiniteRepresentation_complexifiedDerivedAdjoint
    (IG := Chart G) (IK := 𝓘(ℝ, Fin nK → ℝ)) (cartanFixedSubgroup θ).subtype hK
  let hU := hRho.choose
  have hρ := hRho.choose_spec
  have hE (ν : Model (T : Grp (Over S)) →ₗ[ℝ] ℂ) :=
    exists_compactMultiplicityEquiv_normalizedPrincipalSeries
      (IG := Chart G) (IB := 𝓘(ℝ, Fin nB → ℝ)) (IK := 𝓘(ℝ, Fin nK → ℝ))
      Q Q K (Subgroup.inclusion inf_le_left) (fun _ ↦ rfl) rfl
      m' hret hm logA hlogM hlogs hK b k hBK hb hk δ (positiveRoots G T a Y cA) ρ hU hρ ν
  exact ⟨fun ν ↦ (hE ν).choose, fun ν ↦ (hE ν).choose_spec⟩

end OriginalSpherical
end Langlands.RealCoveringGroups
