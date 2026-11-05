import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexRootSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurveTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusMatrix
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Matrix entries of the original root curves in a split Cartan basis -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "Sℝℂ" => specOver ℝ ℂ
local notation "Fℂ" => Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
local notation "L" => specOver ℝ (Polynomial ℝ)

variable {G : Grp (Over (Spec RR))}

local instance chamberStabilizerComplexAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

section Cartan

open LieAlgebra LieModule Opposite TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing

local notation "SR" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (SR ⟶ Grp.X Q)

local instance chamberOver (Q : Grp (Over (Spec RR))) : Q.X.left.Over (Spec RR) := ⟨Q.X.hom⟩
local instance chamberGrpObj (Q : Grp (Over (Spec RR))) :
    GrpObj (Q.X.left.asOver (Spec RR)) := Q.grp
local instance chamberSmooth (Q : Grp (Over (Spec RR))) [h : Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ Spec RR) := h
local instance chamberTopology (Q : Grp (Over (Spec RR))) :
    TopologicalSpace (SR ⟶ Q.X) := realPointsTopology Q.X.left
local instance chamberCharts (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Fin (realPointsDimension Q.X.left) → ℝ) (SR ⟶ Q.X) :=
  realPointsChartedSpace Q.X.left
local instance chamberLieGroup (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (SR ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance chamberT2 (Q : Grp (Over (Spec RR))) [IsAffine Q.X.left] :
    T2Space (SR ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance chamberMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance chamberFiniteDimensional (Q : Grp (Over (Spec RR)))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) := by
  change FiniteDimensional ℝ (Fin (realPointsDimension Q.X.left) → ℝ)
  infer_instance

local notation "Torus" P:arg => (Subobject.underlying.obj P)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matrix conditions in the chamber-stabilizer argument follow from
the original split Cartan and its root vectors. An element of the complex
normalizer preserving the positive root curves belongs to the torus.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_complexTorus_of_normalizes_positive_root_curves
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (Torus P))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha :
      let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (Torus P).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (Torus P).X.hom := hT.smooth
      let j : (SR ⟶ (Torus P).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      (LieGroups.homLieDifferential (I := Chart (Torus P)) (J := Chart G)
        j).toLinearMap.range = a.toSubmodule)
    (h : a) (e : a.root → Tangent G) (he₀ : ∀ α, e α ≠ 0)
    (he : ∀ α, e α ∈ weightSpace (Tangent G) (α.1 : a → ℝ))
    (u : a.root → (L ⟶ G.X))
    (hu : ∀ (i : a.root) (t : ℝ), specOverHom ℝ (Polynomial.aeval t) ≫ u i =
      lieGroupExp (I := Chart G) (t • e i))
    (neg pos : List a.root) (hl : (neg ++ pos).Nodup) (hlmem : ∀ i, i ∈ neg ++ pos)
    (hneg : ∀ i ∈ neg, i.1 h < 0) (hpos : ∀ i ∈ pos, 0 < i.1 h)
    (n : Sℝℂ ⟶ G.X)
    (hnT : n ∈ Subgroup.normalizer (subgroupSchemePoints G P Sℝℂ : Set _))
    (hnPos : n ∈ Subgroup.normalizer (complexRootCurvePoints u pos)) :
    n ∈ subgroupSchemePoints G P Sℝℂ := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (Torus P).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (Torus P).X.hom := hT.smooth
  let : Smooth ((Torus P).X.left ↘ Spec RR) := inferInstanceAs (Smooth (Torus P).X.hom)
  let : Smooth (G.X.left ↘ Spec RR) := inferInstanceAs (Smooth G.X.hom)
  let : GeometricallyConnected (G.X.left ↘ Spec RR) := inferInstanceAs (GeometricallyConnected G.X.hom)
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) (points ℝ G.X.left ℝ) :=
    realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : IsAlgebraicGroup G.X.left (Spec RR) := inferInstance
  obtain ⟨d, f₀, hf₀⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let f₁ : G ⟶ GeneralLinear.groupScheme ℝ d := f₀
  let : IsClosedImmersion f₁.hom.hom.left := hf₀
  obtain ⟨f, hf, hdiag⟩ := exists_closedImmersion_diagonal_on_splitTorus hT P.arrow f₁
  let : IsClosedImmersion f.hom.hom.left := hf
  let j : (SR ⟶ (Torus P).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
  let dj := LieGroups.homLieDifferential (I := Chart (Torus P)) (J := Chart G) j
  have hj : ContMDiff (Chart (Torus P)) (Chart G) ∞ j := by
    let k := P.arrow.hom.hom.left
    let : k.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
    let : IsMonHom (k.asOver (Spec RR)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
    exact contMDiff_realPointsMap (Torus P).X.left k
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Tangent (Torus P), dj h₀ = (h : Tangent G) := by
    change (h : Tangent G) ∈ dj.toLinearMap.range
    rw [show dj.toLinearMap.range = a.toSubmodule from ha]
    exact h.property
  let p (s : ℝ) := lieGroupExp (I := Chart (Torus P)) (s • h₀)
  have hp (s : ℝ) : j (p s) = lieGroupExp (I := Chart G) (s • (h : Tangent G)) := by
    change j (lieGroupExp (I := Chart (Torus P)) (s • h₀)) = _
    rw [lieGroupExp_naturality j hj]
    change lieGroupExp (I := Chart G) (dj (s • h₀)) = _
    rw [map_smul, hh₀]
  let MR := Matrix (Fin d) (Fin d) ℝ
  let MC := Matrix (Fin d) (Fin d) ℂ
  let : CompleteSpace MR := FiniteDimensional.complete ℝ MR
  let r : (SR ⟶ G.X) →* MRˣ := generalLinearRealPointHom G.X.left d f
  have hr : ContMDiff (Chart G) 𝓘(ℝ, MR) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r (continuous_generalLinearRealPointHom G.X.left d f)
  let D := (LieGroups.unitsLieAlgebraEquiv (A := MR)).toLieHom.comp (LieGroups.homLieHom r hr)
  have hexp (s : ℝ) : (r (j (p s)) : MR) = NormedSpace.exp (s • D (h : Tangent G)) := by
    rw [hp, lieGroupExp_naturality r hr, units_val_lieGroupExp, map_smul, map_smul]
    rfl
  let w (i : Fin d) := D (h : Tangent G) i i
  have hw : D (h : Tangent G) = Matrix.diagonal w := by
    apply matrix_eq_diagonal_of_exp_smul
    intro s
    obtain ⟨v, hv⟩ := hdiag ℝ (p s)
    change (r (j (p s)) : MR) = Matrix.diagonal v at hv
    exact ⟨v, (hexp s).symm.trans hv⟩
  let ρ : (Sℝℂ ⟶ G.X) →* MCˣ := generalLinearPointHom G.X.left d ℂ f
  let m : MR →+* MC := (algebraMap ℝ ℂ).mapMatrix
  have hρ : Function.Injective ρ := injective_generalLinearPointHom G.X.left d ℂ f
  have hdiagC : ∀ t ∈ subgroupSchemePoints G P Sℝℂ, ∃ v : Fin d → ℂ,
      (ρ t : MC) = Matrix.diagonal v := by
    intro t ht
    obtain ⟨q, rfl⟩ := (mem_subgroupSchemePoints_iff G P Sℝℂ t).mp ht
    change ∃ v : Fin d → ℂ,
      (GeneralLinear.schemePointsMulEquiv d ℂ ((q ≫ P.arrow.hom.hom) ≫ f.hom.hom) : MC) =
        Matrix.diagonal v
    rw [Category.assoc]
    exact hdiag ℂ q
  have hsep : ∀ i j, w i ≠ w j → ∃ t ∈ subgroupSchemePoints G P Sℝℂ,
      (ρ t : MC) i i ≠ (ρ t : MC) j j := by
    let q := specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p 1
    let t := q ≫ P.arrow.hom.hom
    have ht : t ∈ subgroupSchemePoints G P Sℝℂ :=
      (mem_subgroupSchemePoints_iff G P Sℝℂ t).mpr ⟨q, rfl⟩
    have htmat : (ρ t : MC) = m (r (j (p 1)) : MR) := by
      let y := p 1 ≫ P.arrow.hom.hom ≫ f.hom.hom
      have hy : (GeneralLinear.schemePointsMulEquiv d ℂ
          (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ y) : MC) =
            m (GeneralLinear.schemePointsMulEquiv d ℝ y : MR) :=
        congrArg Units.val (GeneralLinear.schemePointsMulEquiv_mapValue d ℝ (Algebra.ofId ℝ ℂ) y)
      change (GeneralLinear.schemePointsMulEquiv d ℂ ((q ≫ P.arrow.hom.hom) ≫ f.hom.hom) : MC) =
        m (GeneralLinear.schemePointsMulEquiv d ℝ ((p 1 ≫ P.arrow.hom.hom) ≫ f.hom.hom) : MR)
      simpa only [q, y, Category.assoc] using hy
    have hrmat : (r (j (p 1)) : MR) = Matrix.diagonal (fun i ↦ Real.exp (w i)) := by
      rw [hexp, one_smul, hw, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
    intro i k hik
    refine ⟨t, ht, ?_⟩
    rw [htmat, hrmat]
    intro hEq
    apply hik
    apply Real.exp_injective
    apply (algebraMap ℝ ℂ).injective
    change (algebraMap ℝ ℂ) (Matrix.diagonal (fun j ↦ Real.exp (w j)) i i) =
      (algebraMap ℝ ℂ) (Matrix.diagonal (fun j ↦ Real.exp (w j)) k k) at hEq
    simpa only [Matrix.diagonal_apply_eq] using hEq
  have hentries (i : a.root) :
      (0 < i.1 h → ∀ t : ℂ, ∀ j k, w j ≤ w k →
        (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u i) : MC) j k = (1 : MC) j k) ∧
      (i.1 h < 0 → ∀ t : ℂ, ∀ j k, w k ≤ w j →
        (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u i) : MC) j k = (1 : MC) j k) := by
    let c := i.1 h
    have hc : c ≠ 0 := by
      rcases List.mem_append.mp (hlmem i) with hi | hi
      · exact ne_of_lt (hneg i hi)
      · exact ne_of_gt (hpos i hi)
    have hLie : ⁅(h : Tangent G), e i⁆ = c • e i :=
      (mem_weightSpace (M := Tangent G) _ _).mp (he i) h
    have hB : D (h : Tangent G) * D (e i) - D (e i) * D (h : Tangent G) = c • D (e i) := by
      change ⁅D (h : Tangent G), D (e i)⁆ = _
      rw [← D.map_lie, hLie, map_smul]
    have hnil := (isNilpotent_of_commutator_eq_smul hc hB).map m
    have hBC : Matrix.diagonal (algebraMap ℝ ℂ ∘ w) * m (D (e i)) -
        m (D (e i)) * Matrix.diagonal (algebraMap ℝ ℂ ∘ w) = c • m (D (e i)) := by
      have hdm : m (D (h : Tangent G)) = Matrix.diagonal (algebraMap ℝ ℂ ∘ w) := by
        rw [hw]
        ext j k
        change (algebraMap ℝ ℂ) (Matrix.diagonal w j k) =
          Matrix.diagonal (algebraMap ℝ ℂ ∘ w) j k
        by_cases hjk : j = k
        · subst k
          simp
        · simp [Matrix.diagonal_apply_ne _ hjk]
      rw [← hdm, ← m.map_mul, ← m.map_mul, ← m.map_sub, hB]
      exact ((Algebra.ofId ℝ ℂ).toLinearMap.mapMatrix :
        MR →ₗ[ℝ] MC).map_smul c (D (e i))
    obtain ⟨v, hv, hvM⟩ := exists_algebraic_curve_of_lie_eq_smul G.X.left
      (I := Chart G) d f (h : Tangent G) (e i) c hc hLie
    have huv : v = u i :=
      affineLineHom_ext_of_realPoints (Z := G.X) (fun t ↦ (hv t).trans (hu i t).symm)
    have hMat (t : ℂ) : (ρ (specOverHom ℝ (Polynomial.aeval t) ≫ u i) : MC) =
        IsNilpotent.exp (t • m (D (e i))) := by
      rw [← huv]
      exact hvM t
    simpa only [hMat] using nilpotent_exp_smul_opposite_weight_support w hnil hBC
  have hspan : dj.toLinearMap.range ⊔ Submodule.span ℝ (Set.range e) = ⊤ := by
    rw [show dj.toLinearMap.range = a.toSubmodule from ha]
    exact sup_span_root_vectors_eq_top a e he₀
      (fun α ↦ weightSpace_le_genWeightSpace (Tangent G) _ (he α))
  let : IsDominant ((Fℂ).map (orderedRootProduct P.arrow u neg pos)).left :=
    isDominant_complexification_orderedRootProduct P.arrow u neg pos hl hlmem e hu hspan
  exact mem_complexTorus_of_mem_normalizer_of_root_curves P hP hT u neg pos ρ hρ w hdiagC hsep
    (fun i t ↦ algebraic_curve_eval_neg_eq_inv G.X.left (I := Chart G) (e i) (u i) (hu i) t)
    (fun i hi ↦ (hentries i).1 (hpos i hi)) (fun i hi ↦ (hentries i).2 (hneg i hi)) n hnT hnPos

local instance chamberAlgebraicGroup (Q : Grp (Over (Spec RR)))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : IsAlgebraicGroup Q.X.left (Spec RR) := inferInstance

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex normalizer element preserving the positive algebraic roots lies
in the original complex torus. The labeling by algebraic characters is the
comparison with the Lie roots used to prescribe the curves.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_complexTorus_of_preserves_positive_algebraicRoots
    [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (P : Subobject G) (hP : IsGeometricMaximalTorus ℝ ℂ G P)
    (hT : IsSplitTorus ℝ (Torus P))
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)]
    (ha :
      let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
      let : IsAffine (Torus P).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
      let : Smooth (Torus P).X.hom := hT.smooth
      let j : (SR ⟶ (Torus P).X) →* (SR ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op SR)).hom
      (LieGroups.homLieDifferential (I := Chart (Torus P)) (J := Chart G)
        j).toLinearMap.range = a.toSubmodule)
    (h : a) (e : a.root → Tangent G) (he₀ : ∀ α, e α ≠ 0)
    (he : ∀ α, e α ∈ weightSpace (Tangent G) (α.1 : a → ℝ))
    (u : a.root → (L ⟶ G.X))
    (hu : ∀ (i : a.root) (t : ℝ), specOverHom ℝ (Polynomial.aeval t) ≫ u i =
      lieGroupExp (I := Chart G) (t • e i))
    (χ : a.root → CharacterGroup RR (Torus P))
    (hχ :
      let : P.arrow.hom.hom.left.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ i, χ i ≠ (0 : Torus P ⟶ 𝔾ₘ RR) ∧ IsAlgebraicAdjointWeight G.X.left
        (Torus P).X.left P.arrow.hom.hom.left (χ i) (e i))
    (hχall :
      let : P.arrow.hom.hom.left.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
      ∀ ξ : CharacterGroup RR (Torus P), ξ ≠ (0 : Torus P ⟶ 𝔾ₘ RR) →
        (∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left
          (Torus P).X.left P.arrow.hom.hom.left ξ X) → ∃ i, χ i = ξ)
    (neg pos : List a.root) (hl : (neg ++ pos).Nodup) (hlmem : ∀ i, i ∈ neg ++ pos)
    (hneg : ∀ i ∈ neg, i.1 h < 0) (hpos : ∀ i ∈ pos, 0 < i.1 h)
    (n : Sℝℂ ⟶ G.X)
    (hnT : n ∈ Subgroup.normalizer (subgroupSchemePoints G P Sℝℂ : Set _))
    (s : Torus P ≅ Torus P)
    (hs : ∀ t : Sℝℂ ⟶ (Torus P).X,
      t ≫ s.hom.hom.hom ≫ P.arrow.hom.hom = MulAut.conj n (t ≫ P.arrow.hom.hom))
    (hnPos : ∀ i j, s.inv ≫ χ i = χ j → (i ∈ pos ↔ j ∈ pos)) :
    n ∈ subgroupSchemePoints G P Sℝℂ := by
  let T := Torus P
  let i := P.arrow.hom.hom.left
  let : IsClosedImmersion i := hP.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom i
  let : Smooth T.X.hom := hT.smooth
  let : i.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (i.asOver (Spec RR)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : IsAlgebraicGroup G.X.left (Spec RR) := inferInstance
  let r : (SR ⟶ T.X) →* (SR ⟶ G.X) := realPointsMap i
  have hr : ContMDiff (Chart T) (Chart G) ∞ r := contMDiff_realPointsMap T.X.left i
  let di := LieGroups.homLieHom r hr
  have ha' : di.range = a := by
    ext X
    change X ∈ di.toLinearMap.range ↔ X ∈ a.toSubmodule
    rw [show di.toLinearMap.range = a.toSubmodule from ha]
  have hzero (X : Tangent G) : X ∈ di.range ↔ ∀ v : Tangent T, ⁅di v, X⁆ = 0 := by
    constructor
    · rintro ⟨v, rfl⟩
      have hfixed (t : SR ⟶ T.X) : LieGroups.lieAdjoint (I := Chart G) (r t) (di v) = di v := by
        have hconj : (MulAut.conj t).toMonoidHom = MonoidHom.id (SR ⟶ T.X) := by
          apply MonoidHom.ext
          intro b
          change t * b * t⁻¹ = b
          rw [hT.points_mul_comm t b, mul_inv_cancel_right]
        have hAd : LieGroups.lieAdjoint (I := Chart T) t v = v := by
          simp only [LieGroups.lieAdjoint, hconj, LieGroups.homLieDifferential_id,
            ContinuousLinearMap.id_apply]
        have ht := LieGroups.homLieDifferential_adjoint (I := Chart T) (J := Chart G) r hr t v
        rw [hAd] at ht
        exact ht.symm
      exact (lieAdjoint_fixed_iff_lieBracket_zero G.X.left T.X.left i hT (di v)).mp hfixed
    · intro hx
      have hnorm : X ∈ a.normalizer := by
        rw [LieSubalgebra.mem_normalizer_iff']
        intro Y hY
        have hY' : Y ∈ di.range := ha'.symm ▸ hY
        obtain ⟨v, rfl⟩ := hY'
        exact (hx v).symm ▸ a.zero_mem
      rwa [ha', ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := a)]
  let Ξ := CharacterGroup RR T
  let Φ := {ξ : Ξ | ξ ≠ (0 : T ⟶ 𝔾ₘ RR) ∧
    ∃ X : Tangent G, X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left T.X.left i ξ X}
  have hroot (j : a.root) : χ j ∈ Φ := ⟨(hχ j).1, e j, he₀ j, (hχ j).2⟩
  have hp : Set.BijOn (fun ξ : Ξ ↦ (s.inv ≫ ξ : Ξ)) Φ Φ :=
    bijOn_algebraicAdjointRoots_of_complex_conj G.X.left T.X.left i hT n s hs
  have htransport (j k : a.root) (hjk : s.inv ≫ χ j = χ k) :
      ∃ c : ℂ, c ≠ 0 ∧ ∀ t : ℂ,
        MulAut.conj n (specOverHom ℝ (Polynomial.aeval t) ≫ u j) =
          specOverHom ℝ (Polynomial.aeval (c * t)) ≫ u k :=
    exists_algebraic_curve_conj_complexPoint_of_normalizer_weight G.X.left T.X.left i
      hT hzero n s hs (χ j) (hχ j).1 (e j) (e k) (he₀ j) (he₀ k)
      (hχ j).2 (hjk.symm ▸ (hχ k).2) (u j) (u k) (hu j) (hu k)
  apply mem_complexTorus_of_normalizes_positive_root_curves P hP hT a ha h e he₀ he u hu
    neg pos hl hlmem hneg hpos n hnT
  apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
  ext z
  constructor
  · rintro ⟨_, ⟨j, hj, t, rfl⟩, hz⟩
    have hξ : (s.inv ≫ χ j : Ξ) ∈ Φ := hp.1 (hroot j)
    obtain ⟨k, hk⟩ := hχall _ hξ.1 hξ.2
    obtain ⟨c, _, hc⟩ := htransport j k hk.symm
    exact ⟨k, (hnPos j k hk.symm).mp hj, c * t, hz.symm.trans (hc t)⟩
  · rintro ⟨k, hk, t, rfl⟩
    obtain ⟨ξ, hξ, hξk⟩ := hp.2.2 (hroot k)
    obtain ⟨j, hj⟩ := hχall _ hξ.1 hξ.2
    have hjk : s.inv ≫ χ j = χ k := by rw [hj]; exact hξk
    obtain ⟨c, hc, h⟩ := htransport j k hjk
    refine ⟨_, ⟨j, (hnPos j k hjk).mpr hk, t / c, rfl⟩, ?_⟩
    rw [h, div_eq_mul_inv, mul_left_comm c, mul_inv_cancel₀ hc, mul_one]

end Cartan

end Langlands.RealCoveringGroups
