import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential
import Mathlib.Topology.Homotopy.Lifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexTorusRootNormalizer

/-!
# Complex real-form-normalizer transitivity of genuine pseudospherical types

This is the original Lemma 5.4 target, separate from ordinary Weyl invariance.
The real form is the range of the existing real-point complexification map.
Conjugation by an actual complex point lifts through the same original cover.
The displayed automorphisms of the original Cartan and compact preimages are
restrictions of that lift. Representation equivalence expresses the resulting
transitivity on isomorphism classes, without defining an alternative action.

The lifting assertion uses the common monodromy of the original
rank-one rotations.

Home node: `unitary_shimura.pseudospherical_normalizer_transitivity`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra
open scoped ContDiff Manifold

variable {G E EG HG EK HK : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IG : ModelWithCorners ℝ EG HG} {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G] [T2Space G]


set_option backward.isDefEq.respectTransparency false in
/-- The action of a base automorphism on the upper-root exponential
determines the action of its lift on the normalized compact rotation,
provided the base automorphism commutes with the Cartan involution. -/
theorem lift_map_normalizedRootRotation_of_upper_root_action
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (K : Subgroup G)
    [ChartedSpace HK (C.preimage K)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))
    (θ f : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hf : ContMDiff IG IG ∞ f) (hcomm : Function.Commute f θ)
    (α : E ≃ₜ* E) (hα : ∀ x, C.proj (α x) = f (C.proj x))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ X, φ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ X))
    (r : ℝ → C.preimage K)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK)
      (C.proj.comp (C.preimage K).subtype) φ r)
    (s : ℝ)
    (hupper : ∀ t : ℝ, f (lieGroupExp (I := IG) (t • φ sl2E)) =
      lieGroupExp (I := IG) ((s * t) • φ sl2E)) :
    ∀ t : ℝ, α (r t : E) = (r (s * t) : E) := by
  let X := φ sl2E
  let Z := normalizedRootGenerator φ
  let df := LieGroups.homLieDifferential (I := IG) (J := IG) f.toMonoidHom
  let dθ := mulAutDifferential θ hθ hθi
  have hnat (Y : GroupLieAlgebra IG G) :
      f (lieGroupExp (I := IG) Y) = lieGroupExp (I := IG) (df Y) :=
    lieGroupExp_naturality f.toMonoidHom hf Y
  have hX : df X = s • X := by
    have he :
        (fun t : ℝ ↦ lieGroupExp (I := IG) (t • df X)) =
          (fun t : ℝ ↦ lieGroupExp (I := IG) (t • (s • X))) := by
      funext t
      rw [← map_smul, ← hnat, ← mul_smul, mul_comm t s]
      exact hupper t
    have h := congrArg (fun u : ℝ → G ↦ mfderiv 𝓘(ℝ, ℝ) IG u 0 (1 : ℝ)) he
    rw [mfderiv_lieGroupExp_smul_zero, mfderiv_lieGroupExp_smul_zero] at h
    exact h
  have hdcomm (Y : GroupLieAlgebra IG G) : df (dθ Y) = dθ (df Y) := by
    have he : f.toMonoidHom.comp θ.toMonoidHom = θ.toMonoidHom.comp f.toMonoidHom :=
      MonoidHom.ext hcomm
    have h := congrArg (LieGroups.homLieDifferential (I := IG) (J := IG)) he
    rw [LieGroups.homLieDifferential_comp θ.toMonoidHom f.toMonoidHom hθ hf,
      LieGroups.homLieDifferential_comp f.toMonoidHom θ.toMonoidHom hf hθ] at h
    exact congrArg (fun D ↦ D Y) h
  have hF : dθ X = -(φ sl2F) := by
    simpa only [dθ, X, sl2NegativeTranspose_E, map_neg] using (hφ sl2E).symm
  have hZ : Z = X + dθ X := by
    rw [hF]
    exact (normalizedRootGenerator_eq φ).trans (sub_eq_add_neg _ _)
  have hdZ : df Z = s • Z := by
    rw [hZ, map_add, hdcomm, hX, map_smul, smul_add]
  let η (t : ℝ) := C.proj (r t : E)
  have hη : ContMDiff 𝓘(ℝ, ℝ) IG ∞ η := hi.comp hr.1
  have hη0 : η 0 = 1 := by simp only [η, hr.2.1, Subgroup.coe_one, map_one]
  have hηadd (u v : ℝ) : η (u + v) = η u * η v := by
    simp only [η, hr.2.2.1, Subgroup.coe_mul, map_mul]
  have hbase (t : ℝ) : η t = lieGroupExp (I := IG) (t • Z) :=
    (oneParameter_eq_lieGroupExp hη hη0 hηadd t).trans
      (congrArg (fun Y : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • Y)) hr.2.2.2)
  have hproj (t : ℝ) : C.proj (α (r t : E)) = C.proj (r (s * t) : E) := by
    rw [hα]
    change f (η t) = η (s * t)
    rw [hbase, hbase, hnat, map_smul, hdZ, ← mul_smul, mul_comm t s]
  have hcont : Continuous (fun t : ℝ ↦ (r t : E)) := continuous_subtype_val.comp hr.1.continuous
  have heq := hp.eq_of_comp_eq (α.continuous.comp hcont)
    (hcont.comp (continuous_const.mul continuous_id)) (funext hproj) (0 : ℝ)
    (by simp [hr.2.1])
  exact congrFun heq

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidalCategory Matrix.Norms.Operator

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

set_option quotPrecheck false
local notation "GC[" G "]" => ((Over.pullback
  (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))).mapGrp.obj G)
local notation "CG[" G "]" => (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ GC[G].X)

include ϑ hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual complex real-form-normalizing conjugation has a unique
continuous lift to the same original connected nontrivial double cover.
The compatible Cartan is constructed from the given Borel.

Blueprint: unitary_shimura.pseudospherical_normalizer_transitivity
-/
theorem existsUnique_original_cover_lift_of_complex_normalizer
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (g : CG[G])
    (hg : g ∈ Subgroup.normalizer ((realPointComplexificationHom G).range : Set CG[G])) :
    ∃! α : E ≃ₜ* E, ∀ x : E,
      realPointComplexificationHom G (C.proj (α x)) =
        g * realPointComplexificationHom G (C.proj x) * g⁻¹ := by
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  obtain ⟨f, hf⟩ := exists_realPoint_continuousMulEquiv_of_complex_normalizer G g hg
  obtain ⟨α, hα, hu⟩ := existsUnique_lift_on_splitCartan G T hT hSplit ϑ hϑ θ hθ
    (subgroupSchemePoints G B₀ S) hA hc C hp f
  refine ⟨α, fun x ↦ (congrArg (realPointComplexificationHom G) (hα x)).trans (hf _), ?_⟩
  intro β hβ
  exact hu β (fun x ↦ realPointComplexificationHom_injective G ((hβ x).trans (hf _).symm))

attribute [local instance] fdRepModuleReal fdRepScalarTower

include ϑ hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4096 in
/-- The actual complex real-form normalizer is transitive on genuine
pseudospherical Cartan and compact classes, through restrictions of lifts
of actual complex conjugations. The given Borel, involution and connected
nontrivial double cover are retained.

Blueprint: unitary_shimura.pseudospherical_normalizer_transitivity
-/
theorem exists_original_pseudospherical_normalizer_transitivity
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    let j := realPointComplexificationHom G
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
            (∀ δ₁ δ₂ : FDRep ℂ D,
              (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ₁.ρ →
              (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ₂.ρ →
              IsPseudosphericalMType hR δ₁.ρ → IsPseudosphericalMType hR δ₂.ρ →
              ∃ (g : CG[G]) (α : E ≃ₜ* E) (αM : D ≃ₜ* D) (αK : Kt ≃ₜ* Kt),
                g ∈ Subgroup.normalizer (j.range : Set CG[G]) ∧
                (∀ x : E, j (C.proj (α x)) = g * j (C.proj x) * g⁻¹) ∧
                α C.z = C.z ∧
                (∀ x : D, (αM x : E) = α (x : E)) ∧
                (∀ x : Kt, (αK x : E) = α (x : E)) ∧
                Nonempty (Representation.Equiv (δ₁.ρ.comp αM.toMulEquiv.toMonoidHom) δ₂.ρ)) ∧
            (∀ μ₁ μ₂ : FDRep ℂ Kt,
              (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₁.ρ →
              (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₂.ρ →
              pseudosphericalCompactRepresentations hR μ₁ →
              pseudosphericalCompactRepresentations hR μ₂ →
              ∃ (g : CG[G]) (α : E ≃ₜ* E) (αM : D ≃ₜ* D) (αK : Kt ≃ₜ* Kt),
                g ∈ Subgroup.normalizer (j.range : Set CG[G]) ∧
                (∀ x : E, j (C.proj (α x)) = g * j (C.proj x) * g⁻¹) ∧
                α C.z = C.z ∧
                (∀ x : D, (αM x : E) = α (x : E)) ∧
                (∀ x : Kt, (αK x : E) = α (x : E)) ∧
                Nonempty (Representation.Equiv (μ₁.ρ.comp αK.toMulEquiv.toMonoidHom) μ₂.ρ)) := by
  classical
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  obtain ⟨P, hP, hT, hPB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  let B := subgroupSchemePoints G B₀ S
  let A := borelThetaIntersection θ B
  let K := cartanFixedSubgroup θ
  let Kt := C.preimage K
  let M := compactCartanIntersection θ B
  let D := C.preimage M
  let T : Grp (Over (Spec R)) := P
  let i : T ⟶ G := P.arrow
  let i₀ := i.hom.hom.left
  let : IsClosedImmersion i₀ := hP.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom i₀
  let : Smooth T.X.hom := hT.smooth
  let : i₀.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
  let : IsMonHom (i₀.asOver (Spec R)) := inferInstanceAs (IsMonHom i.hom.hom)
  have hA : A = subgroupSchemePoints G P S :=
    borelThetaIntersection_geometricBorel_eq_stable_splitTorus
      G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hstable
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, hconn, hi, a, ha, hs, hsi, hcartan, hneg,
    φ, rot, F, c, hR, hF, hdF, _, hgen, _, e, χ, he, hχ, hχne, hχd, hcd⟩ :=
    exists_normalized_family_on_splitCartan G P hP hT ϑ hϑ θ hθ B hA hc C hp
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := hconn
  let := ha
  let := hR.2.2.2.2.1
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let : HasCentralRadical ℝ Tangent :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hmem (u : A) : (u : S ⟶ G.X) ∈ subgroupSchemePoints G P S := by
      rw [← hA]
      exact u.property
    obtain ⟨p, hp⟩ := (mem_subgroupSchemePoints_iff G P S _).mp (hmem x)
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G P S _).mp (hmem y)
    rw [← hp, ← hq]
    exact (show Commute p q from Langlands.Tori.realPoints_mul_comm T hT p q).map
      (((yonedaGrp.map i).app (op S)).hom)
  let : CommGroup M :=
    { toGroup := inferInstance
      mul_comm := fun x y ↦ Subtype.ext (hcomm ⟨x, x.property.1⟩ ⟨y, y.property.1⟩).eq }
  obtain ⟨hfinite, hMsq⟩ := compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA
  let : Finite M := hfinite
  let : Finite D := finite_preimage_of_finite C M
  let : Fintype D := Fintype.ofFinite D
  obtain ⟨n, j₀, hj₀⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion j₀.hom.hom.left := hj₀
  let U := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace U := FiniteDimensional.complete ℝ U
  let ρ : (S ⟶ G.X) →* Uˣ := generalLinearRealPointHom G.X.left n j₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, U) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left n j₀)
  have hρi := injective_generalLinearRealPointHom G.X.left n j₀
  let Q := IsKilling.rootSystem a
  let b := Classical.choice Q.nonempty_base
  let Cₘ := preimageCover C M
  let m (k : b.support) := prescribedRootElements hR k.val
  have hmgen : Subgroup.closure (Set.range m) = ⊤ :=
    (closure_prescribedRootElements_eq_closure_simple hR hp hi hneg hcomm ρ hρ hρi
      F hF hdF b).symm.trans hgen
  have hmprojgen : Subgroup.closure (Set.range (Cₘ.proj ∘ m)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hmgen, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr Cₘ.surjective
  have hmsq (k : b.support) : m k ^ 2 = 1 ∨ m k ^ 2 = Cₘ.z :=
    prescribedRootElements_sq_eq_one_or_kernel hR k.val (F k.val) (hF k.val) (hdF k.val)
  have hmcenter (k : b.support) (hk : m k ^ 2 = 1) : m k ∈ Subgroup.center D := by
    have hinv : (m k)⁻¹ = m k := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hk)
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply (mul_inv_eq_iff_eq_mul).mp
    apply Subtype.ext
    change (x : E) * (rot k.val Real.pi : E) * (x : E)⁻¹ = (rot k.val Real.pi : E)
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi hneg hcomm x k.val with h | h
    · exact h Real.pi
    · exact (h Real.pi).trans
        ((congrArg (fun y : Kt ↦ (y : E)) ((hR.2.2.2.2.2 k.val).2.1.map_neg Real.pi)).trans
          (congrArg (fun y : D ↦ (y : E)) hinv))
  let J : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map i).app (op S)).hom
  let X (k : a.root) := φ k sl2E
  have heJ (v : GroupLieAlgebra (Chart T) (S ⟶ T.X)) :
      (e v : Tangent) = LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J v := he v
  have hrange : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J).toLinearMap.range =
      a.toSubmodule := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      change LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J u ∈ a.toSubmodule
      exact (heJ u) ▸ (show (e u : Tangent) ∈ a.toSubmodule from (e u).property)
    · intro hv
      obtain ⟨u, hu⟩ := e.surjective ⟨v, hv⟩
      exact ⟨u, (heJ u).symm.trans (congrArg Subtype.val hu)⟩
  have hspan : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G) J).toLinearMap.range ⊔
      Submodule.span ℝ (Set.range X) = ⊤ := by
    rw [hrange]
    refine splitCartan_sup_span_root_vectors_eq_top a X
      (fun k ↦ weightSpace_le_genWeightSpace Tangent _ (hR.2.2.2.2.2 k).1.2.2.2.1) ?_
    intro k hk
    have hh := normalizedRootHom_H_eq_coroot a _ θ hs hsi hneg (hR.2.2.2.2.2 k).1
    change φ k sl2E = 0 at hk
    rw [← sl2_isSl2Triple.lie_e_f, (φ k).map_lie, hk, zero_lie] at hh
    have hzero : IsKilling.coroot k.1 = 0 := Subtype.ext hh.symm
    have htwo := IsKilling.root_apply_coroot (a.isNonZero_coe_root k)
    rw [hzero] at htwo
    have hbad : (0 : ℝ) = 2 := ((k.1 : a →ₗ[ℝ] ℝ).map_zero).symm.trans htwo
    norm_num at hbad
  let embed := realPointComplexificationHom G
  have hCartanTransport (δ₁ δ₂ : FDRep ℂ D)
      (hg₁ : Cₘ.IsGenuine δ₁.ρ) (hg₂ : Cₘ.IsGenuine δ₂.ρ)
      (hδ₁ : IsPseudosphericalMType hR δ₁.ρ) (hδ₂ : IsPseudosphericalMType hR δ₂.ρ) :
      ∃ (g : CG[G]) (α : E ≃ₜ* E) (αM : D ≃ₜ* D) (αK : Kt ≃ₜ* Kt),
        g ∈ Subgroup.normalizer (embed.range : Set CG[G]) ∧
        (∀ x : E, embed (C.proj (α x)) = g * embed (C.proj x) * g⁻¹) ∧
        α C.z = C.z ∧
        (∀ x : D, (αM x : E) = α (x : E)) ∧
        (∀ x : Kt, (αK x : E) = α (x : E)) ∧
        (∀ k : a.root, (∀ t, αK (rot k t) = rot k t) ∨
          (∀ t, αK (rot k t) = rot k (-t))) ∧
        Nonempty (Representation.Equiv (δ₁.ρ.comp αM.toMulEquiv.toMonoidHom) δ₂.ρ) := by
    let := hδ₁.1
    let := hδ₂.1
    obtain ⟨ξ, hξ⟩ := exists_cartan_character_for_endpoint_transport Cₘ m hmprojgen hMsq hmsq
      hmcenter δ₁ δ₂ hg₁ hg₂ (fun k ↦ hδ₁.2 k.val) (fun k ↦ hδ₂.2 k.val)
    let bad (k : b.support) := decide (ξ (Cₘ.proj (m k)) ≠ 1)
    let : ConnectedSpace (S ⟶ G.X) := C.surjective.connectedSpace hp.continuous
    obtain ⟨q, hq, hsq, hg, hgg⟩ := exists_complexNormalizer_with_simpleRoot_signs T G i hT Q b e χ
      hχd X hχne hχ hspan bad
    let g := complexPointMulEquiv G (q ≫ i.hom.hom)
    obtain ⟨f, hf⟩ := exists_realPoint_continuousMulEquiv_of_complex_normalizer G g hg
    have hff : Function.Involutive f := fun x ↦ realPointComplexificationHom_injective G
      ((hf (f x)).trans (by rw [hf x]; exact hgg x))
    obtain ⟨hfθ, hfA⟩ := complexTorus_conjugation_commutes_cartanInvolution
      G P hP.1 hT ϑ hϑ θ hθ B hA q f.toMulEquiv hf hff
    obtain ⟨α, hα, _⟩ := existsUnique_cover_lift_of_algebraic_cartan G P hP.1 hT ϑ hϑ hθ hc hA
      e he hp hR hcartan hneg χ hχ hχd c hcd F hF hdF f
    obtain ⟨αM, αK, hαM, hαK, hαproj, hz⟩ :=
      exists_compactCartan_restrictions_of_cover_lift C θ f.toMulEquiv B hfθ hfA α hα
    let v (k : a.root) := pointAlgHom T.X.left q (characterCoordinate R (χ k))
    let sign (k : a.root) : ℝ := if v k = 1 then 1 else -1
    have hsign (k : a.root) : v k = (sign k : ℂ) := by
      rcases sq_eq_one_iff.mp (hsq k) with h | h
      · simp [v, sign, h]
      · norm_num [v, sign, h]
    have hsmooth : ContMDiff (Chart G) (Chart G) ∞ f :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom f.toMulEquiv.toMonoidHom f.continuous
    have hrot (k : a.root) (t : ℝ) : α (rot k t : E) = (rot k (sign k * t) : E) := by
      apply lift_map_normalizedRootRotation_of_upper_root_action C K hp hi θ f.toMulEquiv hs hsi
        hsmooth hfθ α hα (φ k) (hR.2.2.2.2.2 k).1.2.2.2.2.2 (rot k) (hR.2.2.2.2.2 k).2.1
        (sign k)
      intro u
      apply realPointComplexificationHom_injective G
      change embed (f.toMulEquiv (lieGroupExp (I := Chart G) (u • X k))) =
        embed (lieGroupExp (I := Chart G) ((sign k * u) • X k))
      have happly (x : S ⟶ G.X) :
          embed (f.toMulEquiv x) = g * embed x * g⁻¹ := hf x
      rw [happly]
      let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
      let : Smooth (T.X.left ↘ Spec R) := hT.smooth
      have h := complexTorus_conj_real_root_exponential G.X.left T.X.left i₀ hT (χ k) (hχne k)
        (X k) (hχ k) q (sign k) (hsign k) u
      dsimp only at h
      rw [MulAut.conj_apply] at h
      have hh := congrArg (complexPointMulEquiv G) h
      simp only [map_mul, map_inv] at hh
      exact hh
    have hsignSimple (k : b.support) :
        sign k.val = if ξ (Cₘ.proj (m k)) = 1 then 1 else -1 := by
      by_cases h : ξ (Cₘ.proj (m k)) = 1
      · have hv : v k.val = 1 := by simpa [bad, h] using hq k
        simp [sign, hv, h]
      · have hv : v k.val = -1 := by simpa [bad, h] using hq k
        simp only [sign, hv, if_neg (by norm_num : (-1 : ℂ) ≠ 1), if_neg h]
    have hacts (k : b.support) :
        αM (m k) = if ξ (Cₘ.proj (m k)) = 1 then m k else (m k)⁻¹ := by
      split_ifs with h
      · apply Subtype.ext
        rw [hαM]
        change α (rot k.val Real.pi : E) = (rot k.val Real.pi : E)
        simpa [hsignSimple k, h] using hrot k.val Real.pi
      · apply Subtype.ext
        rw [hαM]
        change α (rot k.val Real.pi : E) = (rot k.val Real.pi : E)⁻¹
        have hreverse : α (rot k.val Real.pi : E) = (rot k.val (-Real.pi) : E) := by
          simpa [hsignSimple k, h] using hrot k.val Real.pi
        exact hreverse.trans
          (congrArg (fun y : Kt ↦ (y : E)) ((hR.2.2.2.2.2 k.val).2.1.map_neg Real.pi))
    refine ⟨g, α, αM, αK, hg, fun x ↦ (congrArg embed (hα x)).trans (hf _),
      hz, hαM, hαK, ?_, ?_⟩
    · intro k
      by_cases h : v k = 1
      · exact Or.inl fun t ↦ Subtype.ext ((hαK _).trans (by simpa [sign, h] using hrot k t))
      · exact Or.inr fun t ↦ Subtype.ext ((hαK _).trans (by simpa [sign, h] using hrot k t))
    · exact hξ αM.toMulEquiv (fun x ↦ Subtype.ext (hαproj x))
        (Subtype.ext ((hαM Cₘ.z).trans hz)) hacts
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, ?_, ?_⟩
  · intro δ₁ δ₂ hg₁ hg₂ hδ₁ hδ₂
    obtain ⟨g, α, αM, αK, hg, hα, hz, hαM, hαK, _, heq⟩ :=
      hCartanTransport δ₁ δ₂ hg₁ hg₂ hδ₁ hδ₂
    exact ⟨g, α, αM, αK, hg, hα, hz, hαM, hαK, heq⟩
  · intro μ₁ μ₂ hg₁ hg₂ hμ₁ hμ₂
    obtain ⟨hs₁, hirr₁, hlev₁⟩ := hμ₁
    obtain ⟨hs₂, hirr₂, hlev₂⟩ := hμ₂
    let := hirr₁
    let := hirr₂
    have hperiod (k : a.root) : rot k (4 * Real.pi) = 1 :=
      IsNormalizedRootRotation.four_pi_of_integrates C hp K (hR.2.2.2.2.2 k).2.1 hi
        (F k) (hF k) (hdF k)
    let j := coveredCartanInclusion hR
    let δ₁ := FDRep.of (μ₁.ρ.comp j)
    let δ₂ := FDRep.of (μ₂.ρ.comp j)
    have hδgen₁ : Cₘ.IsGenuine δ₁.ρ := fun v ↦ hg₁ v
    have hδgen₂ : Cₘ.IsGenuine δ₂.ρ := fun v ↦ hg₂ v
    have hδ₁ : IsPseudosphericalMType hR δ₁.ρ :=
      isPseudosphericalMType_comp_coveredCartanInclusion hR hp hi hneg _ hperiod μ₁.ρ hs₁ hlev₁
    have hδ₂ : IsPseudosphericalMType hR δ₂.ρ :=
      isPseudosphericalMType_comp_coveredCartanInclusion hR hp hi hneg _ hperiod μ₂.ρ hs₂ hlev₂
    obtain ⟨g, α, αM, αK, hg, hα, hz, hαM, hαK, hsgn, heq⟩ :=
      hCartanTransport δ₁ δ₂ hδgen₁ hδgen₂ hδ₁ hδ₂
    have hαs : ContMDiff IK IK ∞ αK :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom αK.toMulEquiv.toMonoidHom αK.continuous
    obtain ⟨hsm, hlev⟩ := hasRepresentationLevelAtMost_comp_of_signed_rotations _ μ₁.ρ hs₁
      αK.toMulEquiv hαs rot (fun k ↦ (hR.2.2.2.2.2 k).2.1.1)
      (fun k ↦ (hR.2.2.2.2.2 k).2.1.2.1) hsgn (1 / 2) hlev₁
    refine ⟨g, α, αM, αK, hg, hα, hz, hαM, hαK, ?_⟩
    apply (nonempty_pseudospherical_compact_equiv_iff hR hp hi hneg hperiod _ _
      (μ₁.ρ.comp αK.toMulEquiv.toMonoidHom) μ₂.ρ hsm hs₂ hlev hlev₂).mpr
    have hj : αK.toMulEquiv.toMonoidHom.comp j = j.comp αM.toMulEquiv.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      apply Subtype.ext
      change (αK (j x) : E) = (αM x : E)
      rw [hαK, hαM] <;> rfl
    have heq' : (μ₁.ρ.comp αK.toMulEquiv.toMonoidHom).comp j =
        (μ₁.ρ.comp j).comp αM.toMulEquiv.toMonoidHom := by
      exact MonoidHom.ext fun x ↦ congrArg μ₁.ρ (DFunLike.congr_fun hj x)
    rw [heq']
    exact heq

end Langlands.RealCoveringGroups
