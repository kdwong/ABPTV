import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerWeylQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitLinearRootData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteClassification

/-! # The original normalizer correspondence

Home node: `unitary_shimura.normalizer_type_correspondence`.
The Cartan and compact subgroups are the inverse images of the original
split Cartan and the fixed points of the original Cartan involution.
The linear case uses the identity projection. The covering case uses the
projection of the central double cover.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (S ⟶ Grp.X X)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] (P : Subobject G)
  (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ (P : Grp _))
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)

local notation "K" => cartanFixedSubgroup θ
local notation "A" => borelThetaIntersection θ B
local notation "A₀" => subgroupSchemePoints G P S

include hϑ hθ hc hA in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3800000 in
/-- The compact normalizer of the prescribed split Cartan represents
every complex Weyl class. The representatives are supplied by the
normalized compact root rotations of the original linear group.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem originalCompactNormalizerQuotient_surjective :
    Function.Surjective (realNormalizerQuotientToComplex G P hP.1 hT K) := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (Subobject.underlying.obj P).X.left :=
    isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (Subobject.underlying.obj P).X.hom := hT.smooth
  obtain ⟨nK, cK, hLK, _, hs, hi, _, a, hCartan, htri, eA,
      heA, ha, _, φ, rot, f, χ, _, hφ, hrot, hf, hdf, hχ, hχall, hdχ, _, _⟩ :=
    exists_original_splitLinear_root_data G P θ hP hT ϑ hϑ hθ hc B hA
  let := cK
  let := hLK
  let := hCartan
  let := htri
  let : Smooth (G.X.left ↘ Spec R) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec R) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  obtain ⟨_, _, _, _, hrad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hθ hc
  let : HasCentralRadical ℝ (Tangent G) := hrad
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  obtain ⟨d, F, hF⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let F' : G ⟶ TauCeti.GeneralLinear.groupScheme ℝ d := F
  let : IsClosedImmersion F'.hom.hom.left := hF
  let L := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace L := FiniteDimensional.complete ℝ L
  let ρ : (S ⟶ G.X) →* Lˣ := generalLinearRealPointHom G.X.left d F'
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, L) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ (continuous_generalLinearRealPointHom G.X.left d F')
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left d F'
  let g (i : a.root) := (rot i (Real.pi / 2) : S ⟶ G.X)
  obtain ⟨_, _, _, _, hbij⟩ :=
    exists_generators_compactNormalizerQuotient_of_derived_coroot_reflections G P hP hT a eA heA
      (fun i ↦ φ i sl2E) (fun i ↦ (sl2Hom_imageTriple (φ i) (hφ i).2.1).e_ne_zero)
      (fun i ↦ (hφ i).2.2.2.1) χ hχ hχall hdχ K g (fun i ↦ (rot i (Real.pi / 2)).property)
      (fun i ↦ normalizedQuarterRotation_lieAdjoint_cartan_derived_of_faithful ρ hρ hρi ha
        (hφ i) (hrot i) (f i) (hf i) (hdf i))
  exact hbij.surjective

variable {E : Type*} [Group E] (p : E →* (S ⟶ G.X))

local notation "Ã" => Subgroup.comap p A
local notation "K̃" => Subgroup.comap p K
local notation "Q" X:arg Y:arg =>
  ↥(Y ⊓ Subgroup.normalizer X) ⧸ Subgroup.subgroupOf X (Y ⊓ Subgroup.normalizer X)

/-- Equation (10.1) for the original split Cartan. The quotient of the
compact normalizer is the Weyl group of the full real normalizer.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def originalCompactNormalizerWeylEquiv (hp : Function.Surjective p) :
    Q Ã K̃ ≃* Q A₀ (⊤ : Subgroup (S ⟶ G.X)) := by
  rw [hA]
  exact coveredCompactNormalizerQuotientEquiv G P p hp hP.1 hT K
    (originalCompactNormalizerQuotient_surjective G P hP hT ϑ hϑ θ hθ hc B hA)

omit [Smooth G.X.hom] [GeometricallyConnected G.X.hom] in
/-- The fixed Cartan type and its compact extension give the bijection
of Lemma 10.2 for the original normalizer. Finiteness of the Cartan
intersection follows from the split-torus comparison and finite kernel
of the projection. -/
private def originalCompactNormalizerTypeEquiv [Finite p.ker]
    {F : Type} [AddCommGroup F] [Module ℂ F]
    (δ : Representation ℂ ↥(Ã ⊓ K̃) F) [Representation.IsIrreducible δ]
    (μ₀ : Representation ℂ K̃ F)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : Ã ⊓ K̃ ≤ K̃)) = δ) :
    WeylType Ã K̃ ≃ NormalizerType δ := by
  let : CompactSpace K := cartanFixedSubgroup_compactSpace_of_compact_realForm
    G.X.left ϑ.hom.hom θ hθ hc
  let : Finite (compactCartanIntersection θ B) :=
    (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  let H := compactCartanIntersection θ B
  let q := p.subgroupComap H
  have hk : Finite q.ker :=
    Finite.of_injective (fun x : q.ker ↦ (⟨(x.val : E), by
      exact congrArg (fun z : H ↦ (z : S ⟶ G.X)) x.property⟩ : p.ker))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : p.ker ↦ (z : E)) h)))
  let : Finite ↥(Ã ⊓ K̃) := q.finite_iff_finite_ker_range.mpr ⟨hk, inferInstance⟩
  let : FiniteDimensional ℂ F := finite_dimensional_of_irreducible δ
  exact compactNormalizerTypeEquiv hδ

/-- ABPTV Lemma 10.2 for the original split Cartan and compact subgroup.
The domain consists of irreducible classes of the Weyl group defined by
the full normalizer. The codomain consists of irreducible classes of the
compact normalizer whose restrictions contain the prescribed Cartan type.
The bijection uses its fixed compact extension.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def originalNormalizerTypeEquiv (hp : Function.Surjective p) [Finite p.ker]
    {F : Type} [AddCommGroup F] [Module ℂ F]
    (δ : Representation ℂ ↥(Ã ⊓ K̃) F) [Representation.IsIrreducible δ]
    (μ₀ : Representation ℂ K̃ F)
    (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : Ã ⊓ K̃ ≤ K̃)) = δ) :
    WeylType A₀ (⊤ : Subgroup (S ⟶ G.X)) ≃ NormalizerType δ :=
  (weylTypeEquivOfMulEquiv
    (originalCompactNormalizerWeylEquiv G P hP hT ϑ hϑ θ hθ hc B hA p hp)).trans
    (originalCompactNormalizerTypeEquiv G P hP hT ϑ θ hθ hc B hA p δ μ₀ hδ)

end Langlands.RealCoveringGroups
