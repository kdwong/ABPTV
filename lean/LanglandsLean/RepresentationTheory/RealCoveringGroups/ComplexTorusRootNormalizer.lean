import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootCurveTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexTorusCharacterValues
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizerTransport

/-! # The action of signed split-torus points on the original real group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "SR" => specOver ℝ ℝ
local notation "SC" => specOver ℝ ℂ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (SR ⟶ Grp.X Q)

local instance torusNormalizerOver (Q : Grp (Over (Spec R))) : Q.X.left.Over (Spec R) := ⟨Q.X.hom⟩
local instance torusNormalizerGrpObj (Q : Grp (Over (Spec R))) :
    GrpObj (Q.X.left.asOver (Spec R)) := Q.grp
local instance torusNormalizerSmooth (Q : Grp (Over (Spec R))) [h : Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ Spec R) := h
local instance torusNormalizerTopology (Q : Grp (Over (Spec R))) : TopologicalSpace (SR ⟶ Q.X) :=
  realPointsTopology Q.X.left
local instance torusNormalizerCharts (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (SR ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance torusNormalizerLie (Q : Grp (Over (Spec R))) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (SR ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance torusNormalizerT2 (Q : Grp (Over (Spec R))) [IsAffine Q.X.left] :
    T2Space (SR ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance torusNormalizerRegularity (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth Q.X.hom] :
    LieGroup (Chart Q) (minSmoothness ℝ 3) (SR ⟶ Q.X) :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
local instance torusNormalizerFinite (Q : Grp (Over (Spec R))) [IsAffine Q.X.left]
    [Smooth Q.X.hom] :
    FiniteDimensional ℝ (Tangent Q) := inferInstanceAs (FiniteDimensional ℝ (Model Q))

private abbrev realPointMap {T G : Grp (Over (Spec R))} (i : T ⟶ G) :
    (SR ⟶ T.X) →* (SR ⟶ G.X) := ((yonedaGrp.map i).app (op SR)).hom

/-- The split Cartan and a nonzero vector in each root space span the
ambient Lie algebra. -/
theorem splitCartan_sup_span_root_vectors_eq_top
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (X : a.root → L) (hX : ∀ j, X j ∈ rootSpace a (j.1 : a → ℝ))
    (h₀ : ∀ j, X j ≠ 0) :
    a.toSubmodule ⊔ Submodule.span ℝ (Set.range X) = ⊤ := by
  classical
  have h := congrArg LieSubmodule.toSubmodule
    (cartan_sup_iSup_rootSpace_eq_top (K := ℝ) (L := L) (H := a))
  simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule,
    LieSubmodule.top_toSubmodule] at h
  apply top_unique
  rw [← h]
  refine sup_le le_sup_left (iSup_le fun β ↦ iSup_le fun hβ ↦ ?_)
  let j : a.root := ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  have hdim : Module.finrank ℝ (rootSpace a β) = 1 := IsKilling.finrank_rootSpace_eq_one β hβ
  have hs : (rootSpace a β).toSubmodule = ℝ ∙ X j :=
    eq_span_singleton_of_mem_of_finrank_eq_one hdim (hX j) (h₀ j)
  rw [hs]
  exact le_sup_of_le_right (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨j, rfl⟩))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A complex point of the split torus whose adjoint root values are signs
normalizes the original real group. Its conjugation squares to the identity
on the real points. The chosen root directions and the torus tangent span
the real Lie algebra. -/
theorem mem_complexNormalizer_of_splitTorus_root_signs
    (T G : Grp (Over (Spec R))) [IsAffine T.X.left] [Smooth T.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] [ConnectedSpace (SR ⟶ G.X)]
    (i : T ⟶ G) (hT : IsSplitTorus ℝ T) {J : Type*} [Fintype J]
    (χ : J → CharacterGroup R T) (X : J → Tangent G)
    (hχ : ∀ j, χ j ≠ (0 : T ⟶ 𝔾ₘ R))
    (hX : let : i.hom.hom.left.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
      ∀ j, IsAlgebraicAdjointWeight G.X.left T.X.left i.hom.hom.left (χ j) (X j))
    (hspan : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (realPointMap i)).toLinearMap.range ⊔ Submodule.span ℝ (Set.range X) = ⊤)
    (q : SC ⟶ T.X) (hsquare : ∀ j, (pointAlgHom T.X.left q (characterCoordinate R (χ j))) ^ 2 = 1) :
    let g := complexPointMulEquiv G (q ≫ i.hom.hom)
    let embed := realPointComplexificationHom G
    g ∈ Subgroup.normalizer (embed.range : Set _) ∧
      ∀ x : SR ⟶ G.X, g * (g * embed x * g⁻¹) * g⁻¹ = embed x := by
  classical
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsTopologicalGroup (SR ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let f := i.hom.hom.left
  let : f.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
  let : IsMonHom (f.asOver (Spec R)) := inferInstanceAs (IsMonHom i.hom.hom)
  let Jreal := realPointMap i
  let Jcomplex : (SC ⟶ T.X) →* (SC ⟶ G.X) := ((yonedaGrp.map i).app (op SC)).hom
  have hJ : ContMDiff (Chart T) (Chart G) ∞ Jreal := contMDiff_realPointsMap T.X.left f
  let d := LieGroups.homLieDifferential (I := Chart T) (J := Chart G) Jreal
  let B := Module.Free.ChooseBasisIndex ℝ (Tangent T)
  let basis : Module.Basis B ℝ (Tangent T) := Module.Free.chooseBasis ℝ (Tangent T)
  let : Fintype B := Fintype.ofFinite B
  let tcurve (j : B) (r : ℝ) : SR ⟶ T.X := lieGroupExp (I := Chart T) (r • basis j)
  let curve (j : J ⊕ B) (r : ℝ) : SR ⟶ G.X :=
    j.elim (fun k ↦ lieGroupExp (I := Chart G) (r • X k)) (fun k ↦ Jreal (tcurve k r))
  have hcurve (j : J ⊕ B) : ContMDiff 𝓘(ℝ, ℝ) (Chart G) ∞ (curve j) := by
    cases j with
    | inl j => exact contMDiff_lieGroupExp_smul (X j)
    | inr j => exact hJ.comp (contMDiff_lieGroupExp_smul (basis j))
  have h₀ (j : J ⊕ B) : curve j 0 = 1 := by
    cases j <;> simp [curve, tcurve, lieGroupExp_zero]
  have hroot (j : J) : rootCompactGenerator (I := Chart G) (curve (.inl j)) (h₀ _) = X j := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact mfderiv_lieGroupExp_smul_zero (X j)
  have htor (j : B) : rootCompactGenerator (I := Chart G) (curve (.inr j)) (h₀ _) =
      d (basis j) := by
    rw [rootCompactGenerator_eq_mfderiv]
    have h : ContMDiff 𝓘(ℝ, ℝ) (Chart T) ∞ (tcurve j) :=
      contMDiff_lieGroupExp_smul (basis j)
    have hzero : tcurve j 0 = 1 := by simp [tcurve, lieGroupExp_zero]
    have hh := mfderiv_comp_apply_of_eq (0 : ℝ) (hJ.mdifferentiableAt (by simp))
      (h.mdifferentiableAt (by simp)) hzero (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) (Chart G) (curve (.inr j)) 0 (1 : ℝ) =
      d (mfderiv 𝓘(ℝ, ℝ) (Chart T) (tcurve j) 0 (1 : ℝ)) at hh
    exact hh.trans (congrArg d (mfderiv_lieGroupExp_smul_zero (basis j)))
  have hd : Submodule.span ℝ (Set.range fun j ↦ d (basis j)) = d.toLinearMap.range := by
    change Submodule.span ℝ (Set.range (d.toLinearMap ∘ basis)) = _
    rw [Set.range_comp, ← Submodule.map_span, basis.span_eq, LinearMap.range_eq_map]
  have hspan' : Submodule.span ℝ
      (Set.range fun j ↦ rootCompactGenerator (I := Chart G) (curve j) (h₀ j)) = ⊤ := by
    apply top_unique
    rw [← hspan, ← hd]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨.inr j, htor j⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨.inl j, hroot j⟩
  have hgen : Subgroup.closure (Set.range fun p : (J ⊕ B) × ℝ ↦ curve p.1 p.2) = ⊤ := by
    rw [closure_curves_eq_connectedComponentOfOne curve hcurve h₀ hspan']
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  let a (j : J) := pointAlgHom T.X.left q (characterCoordinate R (χ j))
  let s₀ (j : J) : ℝ := if a j = 1 then 1 else -1
  have hs₀ (j : J) : s₀ j ^ 2 = 1 := by
    unfold s₀
    split <;> norm_num
  have hval (j : J) : a j = (s₀ j : ℂ) := by
    rcases sq_eq_one_iff.mp (hsquare j) with h | h
    · simp [s₀, show a j = 1 from h]
    · norm_num [s₀, show a j = -1 from h]
  let s (j : J ⊕ B) : ℝ := j.elim s₀ (fun _ ↦ 1)
  let cm := complexPointMulEquiv G
  let inc := specOverHom ℝ (Algebra.ofId ℝ ℂ)
  let g := cm (Jcomplex q)
  let embed := realPointComplexificationHom G
  refine mem_normalizer_range_and_conj_sq_eq_of_signed_generating_curves embed g curve hgen s
    (fun j ↦ by cases j <;> simp [s, hs₀]) ?_
  intro j r
  cases j with
  | inl j =>
    have h := complexTorus_conj_real_root_exponential G.X.left T.X.left f hT (χ j) (hχ j)
      (X j) (hX j) q (s₀ j) (hval j) r
    dsimp only at h
    rw [MulAut.conj_apply] at h
    have hh := congrArg cm h
    simp only [map_mul, map_inv] at hh
    exact hh
  | inr j =>
    let y := tcurve j r
    have hc : Commute q (inc ≫ y) := hT.points_mul_comm q (inc ≫ y)
    have hc' : Commute (Jcomplex q) (inc ≫ Jreal y) := by
      have h := hc.map Jcomplex
      change Commute (Jcomplex q) ((inc ≫ y) ≫ i.hom.hom) at h
      rwa [Category.assoc] at h
    have hg : Commute g (embed (Jreal y)) := hc'.map cm.toMonoidHom
    change g * embed (Jreal y) * g⁻¹ = embed (Jreal (tcurve j (1 * r)))
    rw [hg.eq, mul_inv_cancel_right, one_mul]

/-- Prescribed simple-root signs are realized by a point of the original
complex split torus whose conjugation normalizes the real group and
squares to the identity there. -/
theorem exists_complexNormalizer_with_simpleRoot_signs
    (T G : Grp (Over (Spec R))) [IsAffine T.X.left] [Smooth T.X.hom]
    [IsAffine G.X.left] [Smooth G.X.hom] [ConnectedSpace (SR ⟶ G.X)]
    (i : T ⟶ G) (hT : IsSplitTorus ℝ T) {J W : Type*} [Fintype J]
    [AddCommGroup W] [Module ℝ W]
    (P : RootPairing J ℝ (Module.Dual ℝ W) W) (b : P.Base)
    (e : Tangent T ≃ₗ[ℝ] W) (χ : J → CharacterGroup R T)
    (hχd : ∀ j v, characterTangentFunctional T (χ j) v = P.root j (e v))
    (X : J → Tangent G)
    (hχ : ∀ j, χ j ≠ (0 : T ⟶ 𝔾ₘ R))
    (hX : let : i.hom.hom.left.IsOver (Spec R) := ⟨Over.w i.hom.hom⟩
      ∀ j, IsAlgebraicAdjointWeight G.X.left T.X.left i.hom.hom.left (χ j) (X j))
    (hspan : (LieGroups.homLieDifferential (I := Chart T) (J := Chart G)
        (realPointMap i)).toLinearMap.range ⊔ Submodule.span ℝ (Set.range X) = ⊤)
    (neg : b.support → Bool) :
    ∃ q : SC ⟶ T.X,
      (∀ j : b.support, pointAlgHom T.X.left q (characterCoordinate R (χ j)) =
        if neg j then -1 else 1) ∧
      (∀ j, (pointAlgHom T.X.left q (characterCoordinate R (χ j))) ^ 2 = 1) ∧
      let g := complexPointMulEquiv G (q ≫ i.hom.hom)
      let embed := realPointComplexificationHom G
      g ∈ Subgroup.normalizer (embed.range : Set _) ∧
        ∀ x : SR ⟶ G.X, g * (g * embed x * g⁻¹) * g⁻¹ = embed x := by
  obtain ⟨q, hq, hsq⟩ := exists_complexTorusPoint_with_simpleRoot_signs T hT P b e χ hχd neg
  exact ⟨q, hq, hsq, mem_complexNormalizer_of_splitTorus_root_signs T G i hT χ X hχ hX hspan q hsq⟩

set_option backward.isDefEq.respectTransparency false in
/-- An involutive real conjugation induced by a point of the given complex
split Cartan commutes with the original Cartan involution and fixes the
real points of the split Cartan pointwise. -/
theorem complexTorus_conjugation_commutes_cartanInvolution
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ (P : Grp (Over (Spec R))))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (SR ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (SR ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P SR)
    [CompactSpace (cartanFixedSubgroup θ)]
    (q : SC ⟶ (P : Grp (Over (Spec R))).X) (f : MulAut (SR ⟶ G.X))
    (hf : let g := complexPointMulEquiv G (q ≫ P.arrow.hom.hom)
      ∀ x, realPointComplexificationHom G (f x) = g * realPointComplexificationHom G x * g⁻¹)
    (hff : Function.Involutive f) :
    Function.Commute f θ ∧ ∀ x ∈ borelThetaIntersection θ B, f x = x := by
  let T : Grp (Over (Spec R)) := P
  let i : T.X ⟶ G.X := P.arrow.hom.hom
  let u : SC ⟶ G.X := q ≫ i
  let b := specOverHom ℝ (Algebra.ofId ℝ ℂ)
  let Θ : (SC ⟶ G.X) →* (SC ⟶ G.X) := ((yonedaGrp.map ϑ).app (op SC)).hom
  have hu : Θ u = u⁻¹ := by
    change (q ≫ i) ≫ ϑ.hom.hom = (q ≫ i)⁻¹
    rw [Category.assoc, (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hθ B hA).1,
      GrpObj.comp_inv]
  have hΘ (x : SR ⟶ G.X) : Θ (b ≫ x) = b ≫ θ x := by
    change (b ≫ x) ≫ ϑ.hom.hom = b ≫ θ x
    rw [hθ, Category.assoc]
  have hb : Function.Injective (fun x : SR ⟶ G.X ↦ b ≫ x) := fun _ _ h ↦
    realPointComplexificationHom_injective G (congrArg (complexPointMulEquiv G) h)
  have hf' (x : SR ⟶ G.X) : b ≫ f x = u * (b ≫ x) * u⁻¹ := by
    apply (complexPointMulEquiv G).injective
    rw [map_mul, map_mul, map_inv]
    exact hf x
  constructor
  · intro x
    apply hb
    change b ≫ f (θ x) = b ≫ θ (f x)
    have hc : u * (u * (b ≫ x) * u⁻¹) * u⁻¹ = b ≫ x := by
      rw [← hf', ← hf', hff x]
    have hci : u⁻¹ * (b ≫ x) * u = u * (b ≫ x) * u⁻¹ := by
      calc
        _ = u⁻¹ * (u * (u * (b ≫ x) * u⁻¹) * u⁻¹) * u :=
          congrArg (fun y ↦ u⁻¹ * y * u) hc.symm
        _ = _ := by group
    calc
      b ≫ f (θ x) = u * (b ≫ θ x) * u⁻¹ := hf' _
      _ = u⁻¹ * (b ≫ θ x) * u := by
        have h := congrArg Θ hci
        simpa only [map_mul, map_inv, hu, inv_inv, hΘ] using h
      _ = b ≫ θ (f x) := by
        rw [← hΘ (f x), hf' x, map_mul, map_mul, map_inv, hu, inv_inv, hΘ x]
  · intro x hx
    rw [hA] at hx
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff G P SR x).mp hx
    apply hb
    change b ≫ f x = b ≫ x
    rw [hf', ← hy]
    have hcomm : Commute q (b ≫ y) := hT.points_mul_comm q (b ≫ y)
    have h := hcomm.map (((yonedaGrp.map P.arrow).app (op SC)).hom)
    change Commute u ((b ≫ y) ≫ i) at h
    rw [Category.assoc] at h
    rw [h.eq, mul_inv_cancel_right]

end Langlands.RealCoveringGroups
