import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalClassAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBEndpointCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths
import LanglandsLean.AlgebraicGroups.RootData.TypeBSimpleRootLengths
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizerComparison
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Exceptional pseudospherical central characters in the original Spin family

The home node is `unitary_shimura.spin_pseudospherical_central_characters`, in
`RepresentationTheory.RealCoveringGroups`. The given original algebraic group,
Borel, compact-real-form involution and connected nontrivial double cover are
retained. The family isomorphism uses Mathlib's existing spin group on the
standard signature-(2n+1,2n) quadratic form, with n at least one.

The quadratic form is the existing weighted sum of squares. The Clifford algebra
uses the existing module topology; the spin group retains its actual subtype
carrier. The equivalence with the even norm-one normalizer is proved in
`SpinNormalizerComparison`.

The principal statement retains genuine spectral pseudospherical classes and
actual global-center restrictions. The differential of the Spin vector
action identifies the Lie algebra with the split odd orthogonal algebra.
The original split Cartan then has type B, and the class count follows
from the projected Cartan center and the short-root endpoint.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

/-- Reuse the canonical module topology on the original Clifford algebra. -/
local instance originalSpinCliffordTopology
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M) :
    TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)

local instance originalSpinIsModuleTopology
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M) :
    IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩

/-- Activate the canonical group-continuity theorem on the existing subtype. -/
local instance originalSpinTopologicalGroup
    {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) : IsTopologicalGroup (spinGroup Q) :=
  Langlands.ClassicalAndExceptionalGroups.isTopologicalGroup_spinGroup Q

/-- The actual signed weighted sum of squares in the named exceptional family
is nondegenerate; no signature regularity assumption is added to the principal. -/
theorem nondegenerate_originalSpin_signature (n : ℕ) :
    (QuadraticMap.weightedSumSquares ℝ
      (Sum.elim (fun _ : Fin (2 * n + 1) ↦ (1 : ℝ))
        (fun _ : Fin (2 * n) ↦ (-1 : ℝ)))).Nondegenerate := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  ext i
  exact Pi.mem_spanSubset_iff.mp hx i (by cases i <;> simp)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local instance originalSpinAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

local instance originalSpinFinite : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

include ϑ hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- The original type B class count and common global central character. -/
theorem exists_original_pseudospherical_classes_of_typeB
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) (n : ℕ)
    (hType : ∀ (a : LieSubalgebra ℝ Tangent) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a Tangent] [LieAlgebra.IsSimple ℝ Tangent]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      (∀ X : a, mulAutDifferential θ hs hsi (X : Tangent) = -(X : Tangent)) →
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b (.B (n + 2))) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            let P : ObjectProperty (FDRep ℂ D) :=
              fun π ↦ (preimageCover C (compactCartanIntersection θ B)).IsGenuine π.ρ ∧
                IsPseudosphericalMType hR π.ρ
            let X := Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory P))
            Nat.card X = (if (n + 1) % 2 = 1 then 2 else 1) ∧
              ∃ (j : Subgroup.center E →* Subgroup.center D)
                (χ : X → (Subgroup.center D →* ℂˣ)),
                (∀ z, (((j z : D) : E)) = (z : E)) ∧
                (∀ π : ObjectProperty.FullSubcategory P,
                  HasCentralCharacter π.obj.ρ (χ (Quotient.mk _ π))) ∧
                ∀ x y : X, (χ x).comp j = (χ y).comp j := by
  classical
  let B := subgroupSchemePoints G B₀ S
  let M := compactCartanIntersection θ B
  let D := C.preimage M
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let TT := (T : Grp (Over (Spec R)))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine TT.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth TT.X.hom := hSplit.smooth
  let : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hA).1
  let : Finite D := finite_preimage_of_finite C M
  let J : (S ⟶ TT.X) →* (S ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op S)).hom
  have hcomm (x y : borelThetaIntersection θ B) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hrange : borelThetaIntersection θ B = J.range := hA
    obtain ⟨u, hu⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨v, hv⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hu, ← hv]
    exact (show Commute u v from realPoints_mul_comm TT hSplit u v).map J
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    hχ, _, _, _, hf, hdf, hF, hproj, hi, hneg, hlength, _, eA, heA, hχd, hcd, hgen⟩ :=
      exists_original_metaplectic_root_criterion G T hT hSplit ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let Q := IsKilling.rootSystem a
  let Bform := Q.posRootForm ℤ
  obtain ⟨b, hb⟩ := hType a hs hsi hneg
  obtain ⟨e, hpair, hmax, heven⟩ :=
    Langlands.RootData.exists_typeB_simpleCoordinates_of_hasCartanType Q b hb Bform
  let s : Fin (n + 2) → a.root := fun i ↦ (e i).val
  let q : Fin (n + 2) := Fin.last (n + 1)
  let : Nonempty a.root := ⟨s q⟩
  have hnot := Langlands.RootData.isNotG2_of_hasCartanType_ne_G2 Q b
    (TauCeti.DynkinType.valid_B.mpr (by omega)) hb (by simp)
  let isMeta (α : a.root) := IsMetaplecticRankOneMap
    (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := Chart G) sl2DoubleCover (F α)
  have hsmeta (i : Fin (n + 2)) : isMeta (s i) ↔ i ≠ q :=
    (hlength hnot (s i)).trans (hmax i)
  have hsq (α : a.root) : (prescribedRootElements hR α : E) ^ 2 = 1 ↔ ¬ isMeta α := by
    constructor
    · intro he hm
      have hz := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
        hR hp hi f hf hdf F hproj hF α).mpr hm
      exact C.z_ne_one ((congrArg (fun x : D ↦ (x : E)) hz).symm.trans he)
    · intro hm
      exact congrArg (fun x : D ↦ (x : E))
        (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
          hR hp hi f hf hdf F hproj hF hneg hcomm α hm).1
  have hsSq (i : Fin (n + 2)) : (prescribedRootElements hR (s i) : E) ^ 2 = 1 ↔ i = q :=
    (hsq (s i)).trans ((not_congr (hsmeta i)).trans not_not)
  have hparity (α β : a.root) := lieAdjoint_prescribedRootElement_eq_ite_pairingIn G TT T.arrow hSplit
    eA heA hR hneg α β (χ α) (c β) (hχ α).2 (hχd α) (hcd β) (f β) (hf β) (hdf β)
  have hrow (i j : Fin (n + 2)) :
      LieGroups.lieAdjoint (I := Chart G) (C.proj (prescribedRootElements hR (s j) : E))
        (normalizedRootGenerator (φ (s i))) = if Even (CartanMatrix.B (n + 2) i j)
        then normalizedRootGenerator (φ (s i)) else -normalizedRootGenerator (φ (s i)) := by
    have he : (IsKilling.rootSystem a).pairingIn ℤ (s i) (s j) =
        CartanMatrix.B (n + 2) i j := hpair i j
    rw [hparity, he]
  have hZ : (prescribedRootElements hR (s q) : E) ∈ Subgroup.center E := by
    apply (mem_global_center_iff_fixes_normalized_generators hR hp hcomm _).mpr
    intro α
    rw [hparity, if_pos (heven α)]
  obtain ⟨d, i, hclosed⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion i.hom.hom.left := hclosed
  let A₀ := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A₀ := FiniteDimensional.complete ℝ A₀
  let ρ : (S ⟶ G.X) →* A₀ˣ := generalLinearRealPointHom G.X.left d i
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A₀) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom G.X.left d i)
  have hρi := injective_generalLinearRealPointHom G.X.left d i
  have hgenSimple : Subgroup.closure (Set.range fun i ↦ prescribedRootElements hR (s i)) = ⊤ := by
    have hr : Set.range (fun i ↦ prescribedRootElements hR (s i)) =
        Set.range (fun i : b.support ↦ prescribedRootElements hR i.val) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa [s] using hi⟩⟩
    rw [hr, ← closure_prescribedRootElements_eq_closure_simple hR hp hi hneg hcomm ρ hρ hρi f hf hdf b]
    exact hgen
  let p := (preimageCover C M).proj
  let : CommGroup M :=
    { (inferInstance : Group M) with
      mul_comm x y := Subtype.ext ((hcomm ⟨x, x.property.1⟩ ⟨y, y.property.1⟩).eq) }
  have hprojSimple : Subgroup.closure (Set.range fun i ↦ p (prescribedRootElements hR (s i))) = ⊤ := by
    change Subgroup.closure (Set.range (p ∘ fun i ↦ prescribedRootElements hR (s i))) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hgenSimple]
    exact Subgroup.map_top_of_surjective p (preimageCover C M).surjective
  have hrank : b.support.card = n + 2 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hcard : 2 ^ Fintype.card (Fin (n + 2)) ≤ Nat.card M := by
    rw [Fintype.card_fin, ← hrank]
    exact two_pow_rank_le_natCard_compactCartanIntersection G T hT.1 hSplit ϑ hϑ hθ hA eA b
  obtain ⟨u, hu⟩ := exists_signBasis_of_generates_and_card_le
    (fun i ↦ p (prescribedRootElements hR (s i)))
    (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hA).2 hprojSimple hcard
  have hsimpleSq (j : b.support) : (prescribedRootElements hR j.val : E) ^ 2 = 1 ↔ j = e q := by
    obtain ⟨i, rfl⟩ := e.surjective j
    simpa only [s, e.injective.eq_iff] using hsSq i
  let N := {α : a.root // ¬ isMeta α}
  let α₀ : N := ⟨s q, (hsq _).mp ((hsSq q).mpr rfl)⟩
  let m (α : N) : Subgroup.center D :=
    ⟨prescribedRootElements hR α.val,
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hp hi f hf hdf F hproj hF hneg hcomm α.val α.property).2⟩
  have hm (α : N) : m α = m α₀ := by
    apply Subtype.ext
    apply Subtype.ext
    exact prescribedRootElements_eq_of_unique_involutive_simple
      hR hneg hp f hf hdf ρ hρ hρi b (e q) hsimpleSq hZ α.val ((hsq α.val).mpr α.property)
  let Z₀ := (Subgroup.center D).map p
  let pZ := p.subgroupMap (Subgroup.center D)
  obtain ⟨z, hz, hidx⟩ := exists_typeB_projected_short_index
    hR hneg hcomm s u hu hrow hp hi hgenSimple hsSq
  have hz₀ : pZ (m α₀) = z := Subtype.ext hz.symm
  have hH : Subgroup.closure (Set.range (fun α : N ↦ pZ (m α))) = Subgroup.zpowers z := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨α, rfl⟩
      change pZ (m α) ∈ Subgroup.zpowers z
      rw [hm α, hz₀]
      exact Subgroup.mem_zpowers z
    · apply Subgroup.zpowers_le.mpr
      exact hz₀ ▸ Subgroup.subset_closure ⟨α₀, rfl⟩
  let ε : Subgroup.center D := ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩
  have hm₀ : m α₀ ≠ 1 := by
    intro h
    apply typeB_projected_short_ne_one hR s u hu
    have hp₀ := congrArg (fun t : Subgroup.center D ↦ C.proj ((t : D) : E)) h
    change C.proj (prescribedRootElements hR (s q) : E) = C.proj 1 at hp₀
    exact hp₀.trans C.proj.map_one
  have hm₂ : m α₀ ^ 2 = 1 := Subtype.ext (Subtype.ext ((hsq _).mpr α₀.property))
  have hord : orderOf (m α₀) = 2 := orderOf_eq_prime hm₂ hm₀
  have hzH : ε ∉ Subgroup.closure (Set.range m) := by
    intro h
    have hle : Subgroup.closure (Set.range m) ≤ Subgroup.zpowers (m α₀) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨α, rfl⟩
      rw [hm α]
      exact Subgroup.mem_zpowers _
    have hz' := hle h
    rw [(isOfFinOrder_of_finite (m α₀)).mem_zpowers_iff_mem_range_orderOf, hord] at hz'
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hz'
    have hj' := Finset.mem_range.mp hj
    interval_cases j
    · exact C.z_ne_one (congrArg (fun t : Subgroup.center D ↦ ((t : D) : E))
        (by simpa only [pow_zero] using he.symm : ε = 1))
    · exact typeB_projected_short_ne_one hR s u hu
        ((congrArg (fun t : Subgroup.center D ↦ C.proj ((t : D) : E))
          (by simpa only [pow_one] using he : m α₀ = ε)).trans C.proj_z)
  have hBase := center_le_original_compactCartanIntersection G ϑ hϑ θ hθ hc hG B₀ hB
  have hGlobal : Subgroup.center (S ⟶ G.X) ≤
      Subgroup.closure (Set.range (fun α : N ↦ C.proj ((m α : D) : E))) := by
    intro x hx
    rcases eq_one_or_eq_typeB_short_projection_of_mem_global_center hR hneg hcomm s u hu hrow
      hp hBase hx with rfl | he
    · exact Subgroup.one_mem _
    · exact he.symm ▸ Subgroup.subset_closure ⟨α₀, rfl⟩
  have hCount := natCard_pseudosphericalClasses hR hp hi f hf hdf F hproj hF hneg hcomm hzH
  rw [show Nat.card (Z₀ ⧸ Subgroup.closure (Set.range (fun α : N ↦ pZ (m α)))) = _ from
    (congrArg Subgroup.index hH).trans hidx] at hCount
  obtain ⟨j, hj, hCommon⟩ := pseudosphericalCentralCharacters_common_globalRestriction
    hR hp hi f hf hdf F hproj hF hneg hcomm hGlobal
  let eχ := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hproj hF hneg hcomm
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR,
    hCount, j, (fun x ↦ (eχ x).1), hj, ?_, hCommon⟩
  exact (pseudosphericalClassAction_spec hR hp hi f hf hdf F hproj hF hneg hcomm).1

include ϑ hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- In the original Spin exceptional family there are exactly two
isomorphism classes of irreducible genuine pseudospherical Cartan types,
and their actual global central characters agree.

This is the Spin branch of ABPTV Lemma 5.1(2) for the existing Clifford
Spin group. The identification with the textbook even norm-one
normalizer is the separate statement in `SpinNormalizerComparison`.

Blueprint: unitary_shimura.spin_pseudospherical_central_characters, unitary_shimura.pseudospherical_central_character_exceptions
-/
theorem exists_original_spin_pseudospherical_classes
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (hn : 1 ≤ n)
    (eSpin : (S ⟶ G.X) ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ
        (Sum.elim (fun _ : Fin (2 * n + 1) ↦ (1 : ℝ))
          (fun _ : Fin (2 * n) ↦ (-1 : ℝ))))) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            let P : ObjectProperty (FDRep ℂ D) :=
              fun π ↦ (preimageCover C (compactCartanIntersection θ B)).IsGenuine π.ρ ∧
                IsPseudosphericalMType hR π.ρ
            let X := Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory P))
            Nat.card X = 2 ∧
              ∃ (j : Subgroup.center E →* Subgroup.center D)
                (χ : X → (Subgroup.center D →* ℂˣ)),
                (∀ z, (((j z : D) : E)) = (z : E)) ∧
                (∀ π : ObjectProperty.FullSubcategory P,
                  HasCentralCharacter π.obj.ρ (χ (Quotient.mk _ π))) ∧
                ∀ x y : X, (χ x).comp j = (χ y).comp j := by
  classical
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let : LieAlgebra.IsSimple ℝ Tangent :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  obtain ⟨e⟩ := nonempty_typeBLieEquiv_of_continuous_spin_iso (Chart G) (2 * n) (by omega) eSpin
  have hrank : 2 * n - 2 + 2 = 2 * n := by omega
  have hodd : (2 * n - 2 + 1) % 2 = 1 := by omega
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, hCount, hRest⟩ :=
    exists_original_pseudospherical_classes_of_typeB G ϑ hϑ θ hθ hc C hp hG B₀ hB
      (2 * n - 2) (fun b _ _ _ hs hsi hb ↦ by
        rw [hrank]
        exact exists_hasCartanType_B_of_original_orthogonal_lieEquiv G ϑ hϑ θ hθ hc
          hs hsi (by omega) e.symm b hb)
  exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR,
    by simpa only [if_pos hodd] using hCount, hRest⟩
end Langlands.RealCoveringGroups





