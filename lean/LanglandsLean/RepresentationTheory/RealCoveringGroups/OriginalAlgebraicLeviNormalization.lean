import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSubdiagramRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitBorelCoverRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentIsogeny
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation84

/-! # The two original algebraic Levi applications at a dominant parameter -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.RootData Langlands.Tori
open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup Representation
open scoped CategoryTheory.MonObj Classical ContDiff DirectSum Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "RP" G:arg => (pt ⟶ (Grp.X G))
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (RP G)
local notation "SL" => RealSL 2
local notation "IS" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ

attribute [local instance] originalComponentIsogenyOver originalComponentIsogenyGrp
  originalComponentIsogenyTopology originalComponentIsogenySmooth originalComponentIsogenyConnected
  originalComponentIsogenyAlgebraicGroup originalComponentIsogenyCharts originalComponentIsogenyLieGroup
  originalComponentIsogenyT2 originalComponentIsogenyRegularity originalComponentIsogenyTopologicalGroup
  tangentFiniteDimensional
attribute [local instance 100] LieRing.ofAssociativeRing

section

private theorem referenceCorootBasis_constr_apply
    {I J M N M' N' : Type}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    [AddCommGroup M'] [Module ℝ M'] [AddCommGroup N'] [Module ℝ N']
    (P : RootPairing I ℝ M N) (Q : RootPairing J ℝ M' N') [Q.IsRootSystem]
    (b : P.Base) (b' : Q.Base) (e : b.support ≃ b'.support)
    (q : b.support → ℝ) (x : b.support) :
    (b'.toCoweightBasis.constr ℝ (fun y ↦ q (e.symm y) • P.coroot (e.symm y)))
      (Q.coroot (e x)) = q x • P.coroot x := by
  rw [← b'.toCoweightBasis_apply (e x), Module.Basis.constr_basis, e.symm_apply_apply]

variable {G Gℓ : Grp (Over S)}
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [IsAffine Gℓ.X.left] [Smooth Gℓ.X.hom] [GeometricallyConnected Gℓ.X.hom]
    [IsKilling ℝ (Tangent G)] [IsKilling ℝ (Tangent Gℓ)]

/-- The Cartan map from a based associated group to its original group. -/
def OriginalBasedSplitGroup.associatedCartanMap
    (g : OriginalBasedSplitGroup G) (gℓ : OriginalBasedSplitGroup Gℓ)
    (e : g.base.support ≃ gℓ.base.support) : gℓ.cartan →ₗ[ℝ] g.cartan :=
  letI := g.isCartan
  letI := g.triangularizable
  letI := gℓ.isCartan
  letI := gℓ.triangularizable
  let P := rootSystem g.cartan
  let q (x : g.base.support) : ℝ :=
    if P.IsG2 ∨ ∀ β, (P.posRootForm ℤ).rootLength β ≤ (P.posRootForm ℤ).rootLength x
    then 2 else 1
  gℓ.base.toCoweightBasis.constr ℝ (fun y ↦ q (e.symm y) • P.coroot (e.symm y))

set_option maxHeartbeats 1000000 in
/-- The Cartan map takes the associated simple coroot to the indicated
multiple of the original simple coroot. -/
theorem OriginalBasedSplitGroup.associatedCartanMap_coroot
    (g : OriginalBasedSplitGroup G) (gℓ : OriginalBasedSplitGroup Gℓ)
    (e : g.base.support ≃ gℓ.base.support) :
    letI := g.isCartan
    letI := g.triangularizable
    letI := gℓ.isCartan
    letI := gℓ.triangularizable
    let P := rootSystem g.cartan
    ∀ x : g.base.support,
      g.associatedCartanMap gℓ e ((rootSystem gℓ.cartan).coroot (e x)) =
        (if P.IsG2 ∨ ∀ β, (P.posRootForm ℤ).rootLength β ≤ (P.posRootForm ℤ).rootLength x
          then (2 : ℝ) else 1) • P.coroot x :=
  letI := g.isCartan
  letI := g.triangularizable
  letI := gℓ.isCartan
  letI := gℓ.triangularizable
  fun x ↦ by
    let P := rootSystem g.cartan
    let Q := rootSystem gℓ.cartan
    let q (y : g.base.support) : ℝ :=
      if P.IsG2 ∨ ∀ β, (P.posRootForm ℤ).rootLength β ≤ (P.posRootForm ℤ).rootLength y
      then 2 else 1
    set_option backward.isDefEq.respectTransparency true in
    exact referenceCorootBasis_constr_apply P Q g.base gℓ.base e q x

end

/-- The associated Cartan map on a prescribed connected subdiagram. -/
def OriginalAssociatedSubdiagramRealization.associatedCartanMap
    {I M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing I ℝ M N} {Δ : P.Base}
    {G Gℓ : ConnectedDynkinSubdiagram Δ → Grp (Over S)}
    {original : OriginalSubdiagramRealization Δ G}
    (reference : OriginalAssociatedSubdiagramRealization original Gℓ)
    (E : ConnectedDynkinSubdiagram Δ) :
    letI := original.geometry.affine E
    letI := original.geometry.smooth E
    letI := original.geometry.geometricallyConnected E
    letI := original.geometry.killing E
    letI := reference.geometry.affine E
    letI := reference.geometry.smooth E
    letI := reference.geometry.geometricallyConnected E
    letI := reference.geometry.killing E
    (reference.geometry.based E).cartan →ₗ[ℝ] (original.geometry.based E).cartan :=
  letI := original.geometry.affine E
  letI := original.geometry.smooth E
  letI := original.geometry.geometricallyConnected E
  letI := original.geometry.killing E
  letI := reference.geometry.affine E
  letI := reference.geometry.smooth E
  letI := reference.geometry.geometricallyConnected E
  letI := reference.geometry.killing E
  (original.geometry.based E).associatedCartanMap
    (reference.geometry.based E) (reference.vertices E)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 450000 in
/-- Unitarizability under normalized induction on the covering side, as in (8.2)(a). -/
private def originalCoveringLeviInductionHypothesis
    {V : Type}
    {U : Type}
    {X : Type}
    [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup U]
    [NormedSpace ℂ U]
    [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U]
    [Module.Finite ℂ U]
    [Group X]
    [TopologicalSpace X]
    [IsTopologicalGroup X]
    [T2Space X]
    [ConnectedSpace X]
    (G : Grp (Over S))
    [IsAffine G.X.left]
    [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    [IsSimple ℝ (Tangent G)]
    (C : AlgebraicDoubleCover (RP G) X)
    (hC : IsTopologicalDoubleCover C)
    (B_alg : Subobject G)
    (θ : MulAut (RP G))
    (a : LieSubalgebra ℝ (Tangent G))
    [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (c : a ≃ₗ[ℝ] V)
    (ν : a →ₗ[ℝ] ℂ)
    (Y : a)
    (ℓ : (subgroupSchemePoints G B_alg pt) →* Multiplicative V)
    (κ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) U)
    (U_G : Prop) : Prop :=
    let B := subgroupSchemePoints G B_alg pt
    let K := cartanFixedSubgroup θ
    let I := imaginaryParameterElement a ν
    let s := lieGroupExp (I := Chart G) (I : Tangent G)
    let L_alg := algebraicRealPointCentralizer G s
    let L := subgroupSchemePoints G L_alg pt
    let BL := B.comap L.subtype
    let KL := K.comap L.subtype
    let νV := ν.comp c.symm.toLinearMap
    let r₀ := (Finset.univ.filter (fun α : a.root ↦ 0 < α.val Y ∧ (ν (coroot α.val)).im = 0)).image
      (fun α ↦ (α.val : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let Lhat := C.preimage L
    let BLhat := (preimageCover C L).preimage BL
    let KLhat := (preimageCover C L).preimage KL
    let p_L := C.proj.subgroupComap L
    let hcov := preimage_proj_isCoveringMap C L hC
    let κ_L := κ.comp (Lhat.subtype.subgroupComap (C.preimage K))
    let δ_L := κ_L.comp (Subgroup.inclusion (show BLhat ⊓ KLhat ≤ KLhat from inf_le_right))
    let ℓ_L := ℓ.comp ((C.proj.comp Lhat.subtype).subgroupComap B)
    ∀ (n : ℕ) [ChartedSpace (Fin n → ℝ) L] [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L]
        (m_L : BL →* ↥(BL ⊓ KL)),
        let : ChartedSpace (Fin n → ℝ) Lhat := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
        let : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ Lhat :=
          localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
        ∀ (m₀ : BLhat →* ↥(BLhat ⊓ KLhat)), Continuous m₀ →
          (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
          (p_L.subgroupComap (BL ⊓ KL)).comp m₀ = m_L.comp (p_L.subgroupComap BL) →
          (U_G ↔ normalizedPrincipalSeriesUnitarizable (F := Fin n → ℝ)
            BLhat KLhat m₀ ℓ_L δ_L r₀ νV κ_L)


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 450000 in
/-- Unitarizability under normalized induction on the linear side, as in (8.3)(a). -/
private def originalLinearLeviInductionHypothesis
    {V' : Type}
    [NormedAddCommGroup V']
    [NormedSpace ℝ V']
    [FiniteDimensional ℝ V']
    (G' : Grp (Over S))
    [IsAffine G'.X.left]
    [Smooth G'.X.hom]
    [GeometricallyConnected G'.X.hom]
    [IsKilling ℝ (Tangent G')]
    [IsSimple ℝ (Tangent G')]
    (B_alg' : Subobject G')
    (θ' : MulAut (RP G'))
    (a' : LieSubalgebra ℝ (Tangent G'))
    [a'.IsCartanSubalgebra]
    [IsTriangularizable ℝ a' (Tangent G')]
    (c' : a' ≃ₗ[ℝ] V')
    (ν' : a' →ₗ[ℝ] ℂ)
    (Y' : a')
    (ℓ' : (subgroupSchemePoints G' B_alg' pt) →* Multiplicative V')
    (κ' : Representation ℂ (cartanFixedSubgroup θ') ℂ)
    (U_G' : Prop) : Prop :=
    let B' := subgroupSchemePoints G' B_alg' pt
    let K' := cartanFixedSubgroup θ'
    let I' := imaginaryParameterElement a' ν'
    let s' := lieGroupExp (I := Chart G') (I' : Tangent G')
    let L_alg' := algebraicRealPointCentralizer G' s'
    let L' := subgroupSchemePoints G' L_alg' pt
    let BL' := B'.comap L'.subtype
    let KL' := K'.comap L'.subtype
    let νV' := ν'.comp c'.symm.toLinearMap
    let roots₀' := (Finset.univ.filter (fun α : a'.root ↦ 0 < α.val Y' ∧ (ν' (coroot α.val)).im = 0)).image
      (fun α ↦ (α.val : a' →ₗ[ℝ] ℝ).comp c'.symm.toLinearMap)
    let κ_L' := κ'.comp (L'.subtype.subgroupComap K')
    let δ_L' := κ_L'.comp (Subgroup.inclusion (show BL' ⊓ KL' ≤ KL' from inf_le_right))
    let ℓ_L' := ℓ'.comp (L'.subtype.subgroupComap B')
    ∀ (n' : ℕ) [ChartedSpace (Fin n' → ℝ) L'] [LieGroup 𝓘(ℝ, Fin n' → ℝ) ∞ L']
        (m_L' : BL' →* ↥(BL' ⊓ KL')), Continuous m_L' →
        (∀ z, m_L' (Subgroup.inclusion inf_le_left z) = z) →
        (U_G' ↔ normalizedPrincipalSeriesUnitarizable (F := Fin n' → ℝ)
          BL' KL' m_L' ℓ_L' δ_L' roots₀' νV' κ_L')


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 450000 in
private def realFactorUnitarity
    {G E FE EK A A' I : Type} [Group G] [Group E]
    [TopologicalSpace G] [TopologicalSpace E] [IsTopologicalGroup E]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [ChartedSpace FE G] [LieGroup 𝓘(ℝ, FE) ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    (C : AlgebraicDoubleCover G E) (hC : IsCoveringMap (C.proj : E → G))
    (B K : Subgroup G) [ChartedSpace EK (C.preimage K)]
    (e : I → C.preimage (B ⊓ K)) (v : I → GroupLieAlgebra 𝓘(ℝ, EK) (C.preimage K))
    (m : B →* ↥(B ⊓ K)) (ℓ : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (D : A' →ₗ[ℝ] A) (S₀ : Set (A' →ₗ[ℝ] ℂ)) : Prop :=
    let p := C.proj
    let hc := hC.isLocalHomeomorph
    let : ChartedSpace FE E := localHomeomorphPullbackChartedSpace hc
    let : LieGroup 𝓘(ℝ, FE) ∞ E := localHomeomorphPullback_lieGroup p hc
    ∀ mE : C.preimage B →* C.preimage (B ⊓ K),
      Continuous mE →
      (∀ z, mE (Subgroup.inclusion (Subgroup.comap_mono inf_le_left) z) = z) →
      (p.subgroupComap (B ⊓ K)).comp mE = m.comp (p.subgroupComap B) →
      RealGenuineSphericalComparison (FE := FE) C B K e v mE ℓ roots D S₀

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 450000 in
/-- The real-parameter comparison for one prescribed connected subdiagram. -/
private def originalSubdiagramRealParameterHypothesis
    (G : Grp (Over S))
    [IsAffine G.X.left]
    [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    [IsSimple ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G))
    [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (Δ : (rootSystem a).Base)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    (subdiagram : ConnectedDynkinSubdiagram Δ) : Prop :=
    let H := G_E subdiagram
    let : IsAffine H.X.left := orig.geometry.affine subdiagram
    let : Smooth H.X.hom := orig.geometry.smooth subdiagram
    let : GeometricallyConnected H.X.hom := orig.geometry.geometricallyConnected subdiagram
    let : IsKilling ℝ (Tangent H) := orig.geometry.killing subdiagram
    let geo_H := orig.geometry.based subdiagram
    let T_H := geo_H.torus
    let B_alg_H := geo_H.borel
    let θ_H := geo_H.involution
    let aH := geo_H.cartan
    let : aH.IsCartanSubalgebra := geo_H.isCartan
    let : IsTriangularizable ℝ aH (Tangent H) := geo_H.triangularizable
    let YH := geo_H.direction
    let hBorel_H := geo_H.borelDatum
    let B_H := subgroupSchemePoints H B_alg_H pt
    let K_H := cartanFixedSubgroup θ_H
    let : IsAffine (T_H : Grp (Over S)).X.left := let : IsClosedImmersion T_H.arrow.hom.hom.left := hBorel_H.maximalTorus.1
      isAffine_of_isAffineHom T_H.arrow.hom.hom.left
    let : Smooth (T_H : Grp (Over S)).X.hom := hBorel_H.splitTorus.smooth
    let Borel_H := originalSimpleFactorBorelRealization H T_H
      B_alg_H θ_H aH YH hBorel_H
    let F_B := Fin Borel_H.borelDimension → ℝ
    let F_K := Fin Borel_H.compactDimension → ℝ
    let : ChartedSpace F_B B_H := Borel_H.borelChart
    let : ChartedSpace F_K K_H := Borel_H.compactChart
    let : LieGroup 𝓘(ℝ, F_B) ∞ B_H := Borel_H.borelGroup
    let : LieGroup 𝓘(ℝ, F_K) ∞ K_H := Borel_H.compactGroup
    let norm_H := Borel_H.normalization
    let cH := norm_H.coordinates
    let m_H := norm_H.retraction
    let ℓH := norm_H.logarithm
    let rH := (Finset.univ.filter (fun α : aH.root ↦ 0 < α.val YH)).image
      (fun α ↦ (α.val : aH →ₗ[ℝ] ℝ).comp cH.symm.toLinearMap)
    let X_H := X_E subdiagram
    let : Group X_H := inferInstanceAs (Group (X_E subdiagram))
    let : TopologicalSpace X_H := inferInstanceAs (TopologicalSpace (X_E subdiagram))
    let : IsTopologicalGroup X_H := inferInstanceAs (IsTopologicalGroup (X_E subdiagram))
    let : T2Space X_H := inferInstanceAs (T2Space (X_E subdiagram))
    let : ConnectedSpace X_H := inferInstanceAs (ConnectedSpace (X_E subdiagram))
    let C_H := C_E subdiagram
    let hC_H := hC_E subdiagram
    let cover_H := originalSplitBorelCoverRealization H T_H
      B_alg_H θ_H aH C_H hC_H YH hBorel_H
    let F_T := Fin cover_H.torusDimension → ℝ
    let F_KC := Fin cover_H.compactDimension → ℝ
    let : ChartedSpace F_T (borelThetaIntersection θ_H B_H) := cover_H.torusChart
    let : LieGroup 𝓘(ℝ, F_T) ∞ (borelThetaIntersection θ_H B_H) := cover_H.torusGroup
    let : ChartedSpace F_KC (C_H.preimage K_H) := cover_H.compactChart
    let : LieGroup 𝓘(ℝ, F_KC) ∞ (C_H.preimage K_H) := cover_H.compactGroup
    let : CompactSpace (C_H.preimage K_H) := cover_H.compact
    let hθ_H := cover_H.involutionSmooth
    let hθi_H := cover_H.inverseInvolutionSmooth
    let φ_H := cover_H.rootLieHom
    let ξ_H := cover_H.rotation
    let hR_H := cover_H.rootFamily
    let H_ref := Gℓ_E subdiagram
    let : IsAffine H_ref.X.left := reference.geometry.affine subdiagram
    let : Smooth H_ref.X.hom := reference.geometry.smooth subdiagram
    let : GeometricallyConnected H_ref.X.hom := reference.geometry.geometricallyConnected subdiagram
    let : IsKilling ℝ (Tangent H_ref) := reference.geometry.killing subdiagram
    let geo_ref := reference.geometry.based subdiagram
    let T_ref := geo_ref.torus
    let B_ref := geo_ref.borel
    let θ_ref := geo_ref.involution
    let a_ref := geo_ref.cartan
    let : a_ref.IsCartanSubalgebra := geo_ref.isCartan
    let : IsTriangularizable ℝ a_ref (Tangent H_ref) := geo_ref.triangularizable
    let Y_ref := geo_ref.direction
    let : IsAffine (T_ref : Grp (Over S)).X.left := let : IsClosedImmersion T_ref.arrow.hom.hom.left := geo_ref.borelDatum.maximalTorus.1
      isAffine_of_isAffineHom T_ref.arrow.hom.hom.left
    let : Smooth (T_ref : Grp (Over S)).X.hom := geo_ref.borelDatum.splitTorus.smooth
    let Borel_ref := originalSimpleFactorBorelRealization H_ref T_ref
      B_ref θ_ref a_ref Y_ref geo_ref.borelDatum
    let B_refPoints := subgroupSchemePoints H_ref B_ref pt
    let K_ref := cartanFixedSubgroup θ_ref
    let F_Bref := Fin Borel_ref.borelDimension → ℝ
    let F_Kref := Fin Borel_ref.compactDimension → ℝ
    let : ChartedSpace F_Bref B_refPoints := Borel_ref.borelChart
    let : ChartedSpace F_Kref K_ref := Borel_ref.compactChart
    let : LieGroup 𝓘(ℝ, F_Bref) ∞ B_refPoints := Borel_ref.borelGroup
    let : LieGroup 𝓘(ℝ, F_Kref) ∞ K_ref := Borel_ref.compactGroup
    let norm_ref := Borel_ref.normalization
    let c_ref := norm_ref.coordinates
    let m_ref := norm_ref.retraction
    let ℓ_ref := norm_ref.logarithm
    let Aref := Model (T_ref : Grp (Over S))
    let D_ref_raw := reference.associatedCartanMap subdiagram
    let D_ref := cH.toLinearMap.comp (D_ref_raw.comp c_ref.symm.toLinearMap)
    let r_ref := (Finset.univ.filter (fun α : a_ref.root ↦ 0 < α.val Y_ref)).image
      (fun α ↦ (α.val : a_ref →ₗ[ℝ] ℝ).comp c_ref.symm.toLinearMap)
    let S_ref : Set (Aref →ₗ[ℝ] ℂ) :=
      {z | SphericalPrincipalSeriesUnitarizable (F := Model H_ref)
        (subgroupSchemePoints H_ref B_ref pt) (cartanFixedSubgroup θ_ref)
        m_ref ℓ_ref r_ref z}
    let hRfull : IsNormalizedRootFamily (IG := Chart H)
      (IK := 𝓘(ℝ, F_KC)) (IA := 𝓘(ℝ, F_T))
      C_H B_H K_H (B_H ⊓ K_H)
      θ_H hθ_H hθi_H aH φ_H ξ_H :=
        (compactCartanIntersection_eq θ_H B_H) ▸ hR_H
    realFactorUnitarity (FE := Model H) (EK := F_KC) C_H hC_H
        B_H K_H (prescribedRootElements hRfull) (compactRootVectors hRfull)
        m_H ℓH rH D_ref S_ref

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 450000 in
/-- The comparison at real parameters for the simple factors with nontrivial restricted cover. -/
private def originalLeviRealParameterHypothesis
    (G : Grp (Over S))
    [IsAffine G.X.left]
    [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    [IsSimple ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G))
    [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    : Prop :=
    let R₀ : Set a.root := {α ∈ Δ.support | (ν (coroot α.val)).im = 0}
    let rₛ := Relation.EqvGen.setoid (fun x y : R₀ ↦ x ≠ y ∧ (rootSystem a).pairing x y ≠ 0)
    let J := Quotient rₛ
    let E (i : J) : Set R₀ := {x | Quotient.mk rₛ x = i}
    let includeRoots : R₀ ↪ Δ.support :=
      { toFun := fun x ↦ ⟨x.val, x.property.1⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun x : Δ.support ↦ x.val) h) }
    let E_sub (i : J) := retainedDynkinComponentSubdiagram includeRoots i
    ∀ (i : J), (∃ x : E i, (rootSystem a).IsG2 ∨
      ∀ β, ((rootSystem a).posRootForm ℤ).rootLength β ≤
        ((rootSystem a).posRootForm ℤ).rootLength x.val.val) →
      originalSubdiagramRealParameterHypothesis G a Δ G_E Gℓ_E X_E C_E orig hC_E reference (E_sub i)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 450000 in
/-- The two original algebraic Levis and their simple factors at a
dominant imaginary parameter, with the specified ambient coefficients,
Cartan logarithms, and associated Cartan map. The only hypotheses
are the two assumed induction equivalences and the real-parameter
correspondence on the specified connected covers.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
def OriginalAlgebraicLeviHypotheses
    {V : Type}
    {U : Type}
    {X : Type}
    [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup U]
    [NormedSpace ℂ U]
    [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U]
    [Module.Finite ℂ U]
    [Group X]
    [TopologicalSpace X]
    [IsTopologicalGroup X]
    [T2Space X]
    [ConnectedSpace X]
    (G : Grp (Over S))
    [IsAffine G.X.left]
    [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    [IsKilling ℝ (Tangent G)]
    [IsSimple ℝ (Tangent G)]
    (C : AlgebraicDoubleCover (RP G) X)
    (hC : IsTopologicalDoubleCover C)
    (B_alg : Subobject G)
    (θ : MulAut (RP G))
    (a : LieSubalgebra ℝ (Tangent G))
    [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (c : a ≃ₗ[ℝ] V)
    (ν : a →ₗ[ℝ] ℂ)
    (Δ : (rootSystem a).Base)
    (Y : a)
    (ℓ : (subgroupSchemePoints G B_alg pt) →* Multiplicative V)
    (κ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) U)
    {V' : Type}
    [NormedAddCommGroup V']
    [NormedSpace ℝ V']
    [FiniteDimensional ℝ V']
    (G' : Grp (Over S))
    [IsAffine G'.X.left]
    [Smooth G'.X.hom]
    [GeometricallyConnected G'.X.hom]
    [IsKilling ℝ (Tangent G')]
    [IsSimple ℝ (Tangent G')]
    (B_alg' : Subobject G')
    (θ' : MulAut (RP G'))
    (a' : LieSubalgebra ℝ (Tangent G'))
    [a'.IsCartanSubalgebra]
    [IsTriangularizable ℝ a' (Tangent G')]
    (c' : a' ≃ₗ[ℝ] V')
    (D : a' ≃ₗ[ℝ] a)
    (Δ' : (rootSystem a').Base)
    (Y' : a')
    (ℓ' : (subgroupSchemePoints G' B_alg' pt) →* Multiplicative V')
    (κ' : Representation ℂ (cartanFixedSubgroup θ') ℂ)
    (G_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (G'_E : ConnectedDynkinSubdiagram Δ' → Grp (Over S))
    (Gℓ_E : ConnectedDynkinSubdiagram Δ → Grp (Over S))
    (X_E : ConnectedDynkinSubdiagram Δ → Type)
    [∀ E, Group (X_E E)] [∀ E, TopologicalSpace (X_E E)]
    (C_E : ∀ E, AlgebraicDoubleCover (RP (G_E E)) (X_E E))
    [∀ E, IsTopologicalGroup (X_E E)] [∀ E, T2Space (X_E E)] [∀ E, ConnectedSpace (X_E E)]
    (orig : OriginalSubdiagramRealization Δ G_E)
    (hC_E : ∀ E, letI := orig.geometry.affine E; IsTopologicalDoubleCover (C_E E))
    (_linear : OriginalSubdiagramRealization Δ' G'_E)
    (reference : OriginalAssociatedSubdiagramRealization orig Gℓ_E)
    (U_G : Prop)
    (U_G' : Prop) : Prop :=
    ∃ (_ : originalCoveringLeviInductionHypothesis G C hC B_alg θ a c ν Y ℓ κ U_G),
    ∃ (_ : originalLinearLeviInductionHypothesis G' B_alg' θ' a' c' (ν.comp D.toLinearMap)
      Y' ℓ' κ' U_G'),
    ∃ (_ : originalLeviRealParameterHypothesis G a ν Δ G_E Gℓ_E X_E C_E orig hC_E reference),
    True

end Langlands.RealCoveringGroups
