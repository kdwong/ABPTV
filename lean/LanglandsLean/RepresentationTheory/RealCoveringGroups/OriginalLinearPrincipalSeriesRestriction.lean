import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearPseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelDistinguishedRestriction

/-!
# Principal-series restriction for the original pseudospherical character family

The original coroot endpoint criterion supplies the character condition on
the actual compact Cartan. The original compact component theorem supplies
component meeting, and the geometric Borel maps then give restriction of the
principal series and distinguished constituent for every such character.

## Conversion glossary

`Multiplicative (Model T)` expresses the additive split logarithm as a group
homomorphism. The action of a character on the complex line is its usual
scalar multiplication, expressed through the existing algebra map into
complex-linear endomorphisms. The original character remains the input.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Topology
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj
  originalCompactComponentsSmooth originalCompactComponentsTopology originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsRegularity originalCompactComponentsT2
  originalCompactComponentsFinite originalCompactComponentsAlgClosure

local notation "RR" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "Model" X:arg => (Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Chart" X:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X X))) → ℝ)
local notation "Tangent" X:arg => GroupLieAlgebra (Chart X) (SR ⟶ Grp.X X)

variable (G : Grp (Over (Spec RR))) (P : Subobject G)
  [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
  [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]
  (θ : MulAut (SR ⟶ G.X))

local notation "T" => (P : Grp (Over (Spec RR)))
local notation "j" => P.arrow.hom.hom
local notation "KC" => cartanFixedSubgroup θ
local notation "MC" => (KC ⊓ subgroupSchemePoints G P SR)

private theorem lower_mem_opposite_rootSpace_of_cartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] (a : LieSubalgebra ℝ L)
    [LieRing.IsNilpotent a]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (α : a → ℝ) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hE : φ sl2E ∈ weightSpace L α)
    (hτ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X)) :
    φ sl2F ∈ rootSpace a (-α) := by
  have hF : φ sl2F = -ϑ (φ sl2E) := by
    have h := hτ sl2E
    rw [sl2NegativeTranspose_E, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  apply weightSpace_le_genWeightSpace L (-α)
  apply (mem_weightSpace (M := L) _ _).mpr
  intro h
  have he := (mem_weightSpace (M := L) _ _).mp hE h
  change ⁅(h : L), φ sl2E⁆ = α h • φ sl2E at he
  change ⁅(h : L), φ sl2F⁆ = (-α) h • φ sl2F
  calc
    ⁅(h : L), φ sl2F⁆ = -ϑ ⁅-(h : L), φ sl2E⁆ := by
      rw [hF, lie_neg, ϑ.map_lie, map_neg, ha, neg_neg]
    _ = -ϑ ((-α h) • φ sl2E) := by rw [neg_lie, he, neg_smul]
    _ = (-α) h • φ sl2F := by rw [map_smul, hF]; simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original normalized root data, algebraic coroot character condition,
and geometric Borel give distinguished spherical restriction on the original
function spaces. Component meeting, the inducing character condition and the
geometric differential hypotheses are derived for these same original data.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_linear_principalSeries_restriction
    {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)]
    [BoundarylessManifold 𝓘(ℝ, EK) (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ) (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hK : ContMDiff 𝓘(ℝ, EK) (Chart G) ∞ (KC).subtype)
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)]
    (eA : Tangent T ≃ₗ[ℝ] a)
    (heA : let J : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      ∀ v, (eA v : Tangent G) =
        LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v)
    (ha : ∀ x : a, mulAutDifferential θ hs hi (x : Tangent G) = -(x : Tangent G))
    (hab : ∀ x y : a, ⁅(x : Tangent G), (y : Tangent G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G)
    (rot : a.root → ℝ → KC)
    (hφ : ∀ i : a.root, IsNormalizedRootHom (C := ↥KC) (IG := Chart G) (IC := 𝓘(ℝ, EK))
      a (KC).subtype θ hs hi i (φ i))
    (hr : ∀ i, IsNormalizedRootRotation (K := ↥KC) (IG := Chart G) (IK := 𝓘(ℝ, EK))
      (KC).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* (SR ⟶ G.X))
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i))
    (hdf : ∀ i (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f i) 1 v = φ i (sl2TangentLieEquiv v))
    (χ : a.root → CharacterGroup RR T)
    (hχ : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ i, χ i ≠ (0 : T ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (T).X.left (j).left (χ i) (φ i sl2E))
    (hχall : let : (j).left.IsOver (Spec RR) := ⟨Over.w j⟩
      ∀ ξ : CharacterGroup RR T, ξ ≠ (0 : T ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T).X.left (j).left ξ X) →
          ∃ i, χ i = ξ)
    (hdχ : ∀ i v, characterTangentFunctional T (χ i) v = i.1 (eA v))
    (c : a.root → CocharacterGroup RR T)
    (hdc : ∀ i, mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c i ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ) = φ i sl2H)
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over (Spec RR))).X.hom]
    [GeometricallyConnected (B : Grp (Over (Spec RR))).X.hom]
    (hPB : P ≤ B)
    (hA : borelThetaIntersection θ (subgroupSchemePoints G B SR) = subgroupSchemePoints G P SR)
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB (subgroupSchemePoints G B SR)]
    [LieGroup 𝓘(ℝ, EB) ∞ (subgroupSchemePoints G B SR)] :

    let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
    let Q := subgroupSchemePoints G B SR
    let M := compactCartanIntersection θ Q
    let iM : M →* Q := Subgroup.inclusion
      ((compactCartanIntersection_eq θ Q).le.trans inf_le_left)
    M = MC ∧ ∃ endpoints : a.root → M,
      (∀ i, (endpoints i : SR ⟶ G.X) = cocharacterRealMap (c i ≫ P.arrow) (-1)) ∧
      ∃ m : Q →* M, ∃ logA : Q →* Multiplicative (Model T),
        Continuous m ∧
        ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Model T) ∞ (fun y : Q ↦ (logA y).toAdd) ∧
        (∀ y : Q, (y : SR ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (SR ⟶ G.X) →
          (m y : SR ⟶ G.X) ∈ Subgroup.connectedComponentOfOne (SR ⟶ G.X)) ∧
        (∀ x : M, m (iM x) = x) ∧
        ∀ δ : M →* ℂˣ, (∀ i, (δ (endpoints i) : ℂ) ≠ -1) →
          let δrep : Representation ℂ M ℂ :=
            (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp δ)
          ∃ mu : Representation ℂ KC ℂ,
            mu.comp (Subgroup.inclusion
              ((compactCartanIntersection_eq θ Q).le.trans inf_le_right)) = δrep ∧
            (∀ x ∈ Subgroup.connectedComponentOfOne KC, mu x = 1) ∧
            (∀ l : (Subgroup.connectedComponentOfOne (SR ⟶ G.X)).comap (KC).subtype,
              mu (l : KC) = 1) ∧
            ∀ (positiveRoots : Finset (Model T →ₗ[ℝ] ℝ)) (ν : Model T →ₗ[ℝ] ℂ),
              HasSphericalDistinguishedPrincipalSeriesRestriction
                (EG := Model G) (EK := EK) Q KC M m logA δrep mu positiveRoots ν := by
  let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup KC := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  dsimp only
  let Q := subgroupSchemePoints G B SR
  let M := compactCartanIntersection θ Q
  have hM : M = MC := by
    change borelThetaIntersection θ Q ⊓ KC = _
    rw [hA, inf_comm]
  let eM : M ≃* ↥MC := MulEquiv.subgroupCongr hM
  let S₀ := Subgroup.connectedComponentOfOne (SR ⟶ G.X)
  let : S₀.Normal := connectedComponentOfOne_normal _
  let q := QuotientGroup.mk' S₀
  let qM := q.comp (MC).subtype
  let qK := q.comp (KC).subtype
  obtain ⟨_, _, _, _, hRad⟩ :=
    exists_derived_cartanForm_posDef_of_compact_realForm G ϑ hϑ θ hreal hc
  let : HasCentralRadical ℝ (Tangent G) := hRad
  obtain ⟨_, _, _, hkerK, mOld, hmOld, hcriteria, hcompactCriteria⟩ :=
    original_linear_pseudospherical_types G P θ (IK := 𝓘(ℝ, EK)) hP hT
      ϑ hϑ hreal hc hs hi hK a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ c hdc
  specialize hcompactCriteria (V := ℂ)
  obtain ⟨hMmeetOld, _⟩ :=
    exists_original_compactCartan_mem_connectedComponent G P θ hP hT ϑ hϑ hreal hc hs hi
      a eA heA ha hab φ rot hφ hr f hf hdf χ hχ hχall hdχ
  have hmeet (g : SR ⟶ G.X) : ∃ x : M, (x : SR ⟶ G.X) ∈ connectedComponent g := by
    obtain ⟨x, hx⟩ := hMmeetOld g
    exact ⟨eM.symm x, hx⟩
  let tIncl : (SR ⟶ (T).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
  have hrange : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
      tIncl).toLinearMap.range = a.toSubmodule := by
    ext X
    constructor
    · rintro ⟨v, rfl⟩
      exact (heA v) ▸ (eA v).property
    · intro hX
      obtain ⟨v, hv⟩ := eA.surjective ⟨X, hX⟩
      exact ⟨v, (heA v).symm.trans (congrArg Subtype.val hv)⟩
  have hfn (i : a.root) : f i ≠ 1 := by
    intro hi₀
    apply (hφ i).2.1
    apply LieHom.ext
    intro Y
    obtain ⟨X, rfl⟩ := sl2TangentLieEquiv.surjective Y
    have hd := hdf i X
    rw [hi₀] at hd
    change mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G)
      (fun _ : RealCoveringGroup.RealSL 2 ↦ (1 : SR ⟶ G.X)) 1 X =
        φ i (sl2TangentLieEquiv X) at hd
    rw [mfderiv_const] at hd
    change (0 : Tangent G) = φ i (sl2TangentLieEquiv X) at hd
    change φ i (sl2TangentLieEquiv X) = (0 : Tangent G)
    exact hd.symm
  have hdf' (i : a.root)
      (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)) :
      LieGroups.homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) (f i) X =
        φ i (sl2TangentLieEquiv X) := hdf i X
  have hE (i : a.root) : φ i sl2E ∈ rootSpace a (i.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace (Tangent G) _ (hφ i).2.2.2.1
  have hF (i : a.root) : φ i sl2F ∈ rootSpace a (-(i.1 : a → ℝ)) :=
    lower_mem_opposite_rootSpace_of_cartan a (mulAutDifferential θ hs hi) ha
      (i.1 : a → ℝ) (φ i)
      (hφ i).2.2.2.1 (hφ i).2.2.2.2.2
  obtain ⟨m, logA, hmc, hlogs, hmcomp, hret, b, k, hbs, hks, hbk, honK,
      hcompact, hfull⟩ :=
    exists_geometricBorel_distinguished_principalSeries_restriction
      B P hB hBclosed hP.1 hT hPB a hrange f φ hf hfn hdf' hE hF
      ϑ hϑ θ hreal hc hA hmeet (EG := Model G) (EB := EB) (EK := EK)
  let endpoints (i : a.root) : M := eM.symm (mOld i)
  refine ⟨hM, endpoints, hmOld, m, logA, hmc, hlogs, hmcomp, hret, ?_⟩
  intro δ hδ
  let δrep : Representation ℂ M ℂ :=
    (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp δ)
  let δOld := δ.comp eM.symm.toMonoidHom
  have hδOld : ∀ i, (δOld (mOld i) : ℂ) ≠ -1 := hδ
  have htrivOld : ∀ x ∈ qM.ker, δOld x = 1 :=
    (hcriteria δOld).2.1.mp ((hcriteria δOld).1.mp hδOld)
  have htriv (x : M) (hx : (x : SR ⟶ G.X) ∈ S₀) : δ x = 1 := by
    have hxOld : eM x ∈ qM.ker := by
      apply MonoidHom.mem_ker.mpr
      exact (QuotientGroup.eq_one_iff _).mpr hx
    have h := htrivOld (eM x) hxOld
    change δ (eM.symm (eM x)) = 1 at h
    simpa only [eM.symm_apply_apply] using h
  have hδrep (x : M) (hx : (x : SR ⟶ G.X) ∈ S₀) : δrep x = 1 := by
    change algebraMap ℂ (Module.End ℂ ℂ) (δ x : ℂ) = 1
    rw [htriv x hx, Units.val_one, map_one]
  obtain ⟨mu, hmuδ, hmuL, hrest⟩ := hfull δrep hδrep
  refine ⟨mu, hmuδ, ?_, hmuL, hrest⟩
  intro x hx
  have hxQ : x ∈ qK.ker := hkerK.symm ▸ hx
  have hxG : (x : SR ⟶ G.X) ∈ S₀ :=
    (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hxQ)
  exact hmuL ⟨x, hxG⟩

end Langlands.RealCoveringGroups
