import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.SplitBorelIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.SplitTorusTrace

/-!
# The Borel associated to a split Cartan subalgebra

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A regular element of the Lie algebra of an original split torus
whose Lie algebra is a split Cartan gives a smooth geometrically
connected subgroup with solvable complex points and the prescribed
nonnegative root-space differential image. -/
theorem exists_solvableSubgroup_with_splitBorel_differential
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S))) :
    let A := (T : Grp (Over S))
    letI : IsClosedImmersion T.arrow.hom.hom.left := hT
    letI : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    letI : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map T.arrow).app (op pt)).hom)
        ).toLinearMap.range = a.toSubmodule →
      ∀ H : a, (∀ α : a.root, α.1 H ≠ 0) →
        ∃ (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
          (hsm : Smooth (P : Grp (Over S)).X.hom),
          letI : IsClosedImmersion P.arrow.hom.hom.left := hP
          letI : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
          letI := hsm
          GeometricallyConnected (P : Grp (Over S)).X.hom ∧
          Group.IsSolvable (specOver ℝ ℂ ⟶ (P : Grp (Over S)).X) ∧
          (LieGroups.homLieDifferential (I := Chart (P : Grp (Over S))) (J := Chart G)
            (show (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ G.X) from
              ((yonedaGrp.map P.arrow).app (op pt)).hom)).toLinearMap.range =
            a.toSubmodule ⊔ ⨆ α : {α : a.root // 0 < α.1.1 H},
              (rootSpace a (α.1.1 : a → ℝ)).toSubmodule := by
  dsimp only
  let A := (T : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha H hreg
  obtain ⟨n, ρ, w, m, c, P, s, p, hρ, hm, hmat, hc, hP, hPpts,
      hs, hsp, hr, hsm, hconn, hsolv⟩ :=
    exists_regularCartan_filtration_splitTorus_projection T hT hSplit a ha H hreg
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine (P : Grp (Over S)).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (P : Grp (Over S)).X.hom := hsm
  let : GeometricallyConnected (P : Grp (Over S)).X.hom := hconn
  let U := equalizerSubobject (p ≫ s) (0 : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel ρ m P hP hPpts (p ≫ s) hr).1
  let : IsAffine (U : Grp (Over S)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let : Smooth (U : Grp (Over S)).X.hom := specializationKernel_smooth ρ m P hP hPpts (p ≫ s) hr
  exact ⟨P, hP, hsm, hconn, hsolv ℂ,
    filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
      a H ρ m w hm hmat P hP hPpts T.arrow s p hsp hs ha hr U rfl⟩

end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The sum of the Cartan and its positive root spaces is self-normalizing. -/
theorem nonnegativeRootSubalgebra_normalizer_eq_self
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : Module.Dual ℂ h, rootSpace h (α : h → ℂ) ≠ ⊥ →
      (α H).re = 0 → α = 0) :
    (nonnegativeRootSubalgebra h H).normalizer = nonnegativeRootSubalgebra h H := by
  let B := nonnegativeRootSubalgebra h H
  let M := positiveRootSubalgebra h (-H)
  have hh : h ≤ B := by
    change h.toSubmodule ≤ B.toSubmodule
    exact le_sup_left.trans (nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hreg).ge
  have hcompl : IsCompl M.toSubmodule B.toSubmodule := by
    simpa only [M, B, neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  let N : LieSubmodule ℂ h L :=
    { toSubmodule := B.normalizer.toSubmodule
      lie_mem := by
        intro x y hy
        exact B.normalizer.lie_mem (B.le_normalizer (hh x.property)) hy }
  change B.normalizer = B
  apply le_antisymm _ B.le_normalizer
  change N.toSubmodule ≤ B.toSubmodule
  have hN := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := N))
  rw [hN, LieSubmodule.iSup_toSubmodule]
  apply iSup_le
  intro α x hx
  change x ∈ B.normalizer ∧ x ∈ rootSpace h (α : h → ℂ) at hx
  let a : Module.Dual ℂ h := α.toLinear
  by_cases hα : 0 ≤ (α H).re
  · change x ∈ (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 ≤ (a H).re),
      rootSpace h (a : h → ℂ)).toSubmodule
    have hχ : x ∈ ⨆ (_ : 0 ≤ (a H).re), rootSpace h (a : h → ℂ) :=
      LieSubmodule.mem_iSup_of_mem hα hx.2
    exact LieSubmodule.mem_iSup_of_mem a hχ
  · have hs (y : L) (hy : y ∈ rootSpace h (α : h → ℂ)) : y ∈ M := by
      change y ∈ (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
        rootSpace h (a : h → ℂ)).toSubmodule
      have hα' : 0 < (a (-H)).re := by
        simpa only [a, map_neg, Complex.neg_re, neg_pos, Weight.toLinear_apply] using lt_of_not_ge hα
      have hχ : y ∈ ⨆ (_ : 0 < (a (-H)).re), rootSpace h (a : h → ℂ) :=
        LieSubmodule.mem_iSup_of_mem hα' hy
      exact LieSubmodule.mem_iSup_of_mem a hχ
    have hBx : ⁅(H : L), x⁆ ∈ B := (B.mem_normalizer_iff' x).mp hx.1 _ (hh H.property)
    have hMx : ⁅(H : L), x⁆ ∈ M := hs _ ((rootSpace h (α : h → ℂ)).lie_mem (x := H) hx.2)
    have hz : ⁅(H : L), x⁆ = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hMx hBx
    let D := LieModule.toEnd ℂ h L H - (α H) • (1 : Module.End ℂ L)
    have hDx : D x = -(α H) • x := by
      change ⁅(H : L), x⁆ - (α H) • x = -(α H) • x
      rw [hz, zero_sub, neg_smul]
    have hp (n : ℕ) : (D ^ n) x = (-(α H)) ^ n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hDx, smul_smul, pow_succ]
    obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace L (α : h → ℂ) x).mp hx.2 H
    change (D ^ k) x = 0 at hk
    rw [hp] at hk
    have hne : α H ≠ 0 := by
      intro he
      exact hα (by simp [he])
    have hx0 := (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hne))
    rw [hx0]
    exact B.toSubmodule.zero_mem


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

/-- The complexified standard split Borel contains its Killing orthogonal
and is self-normalizing in the complexified Lie algebra. -/
theorem complexified_splitBorel_orthogonal_le_and_normalizer_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0) (b : LieSubalgebra ℝ L)
    (hb : b.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) :
    let W := complexifiedLieSubalgebra b
    (killingForm ℂ (ℂ ⊗[ℝ] L)).orthogonal W.toSubmodule ≤ W.toSubmodule ∧
      W.normalizer = W := by
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let HC := complexifiedCartanVector a H
  have hregC := complexifiedCartanVector_regular_re a H hreg
  have hbC : (complexifiedLieSubalgebra b).toSubmodule =
      aC.toSubmodule ⊔ (positiveRootSubalgebra aC HC).toSubmodule :=
    complexified_borel_eq_cartan_sup_positive a H b hb
  dsimp only
  constructor
  · rw [hbC, killing_orthogonal_cartan_sup_positive_eq aC HC hregC]
    exact le_sup_right
  · have he : complexifiedLieSubalgebra b = nonnegativeRootSubalgebra aC HC := by
      apply LieSubalgebra.toSubmodule_injective
      rw [hbC, nonnegative_rootSubalgebra_eq_cartan_sup_positive aC HC hregC]
    rw [he, nonnegativeRootSubalgebra_normalizer_eq_self aC HC hregC]

set_option backward.isDefEq.respectTransparency false in
/-- A standard split Borel contains its trace orthogonal and is self-normalizing. -/
theorem complexified_splitBorel_traceOrthogonal_eq_and_normalizer_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {n : ℕ}
    (ρ : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (τ : L ≃ₗ⁅ℝ⁆ L) (hpos : ∀ x ≠ 0, 0 < -matrixTracePairing ρ (τ x) x)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hweight : ∀ r, rootSpace a r = weightSpace L r)
    (hweightC : letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra :=
      isCartanSubalgebra_complexifiedLieSubalgebra a
      ∀ r, rootSpace (complexifiedLieSubalgebra a) r = weightSpace (ℂ ⊗[ℝ] L) r)
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0) (b : LieSubalgebra ℝ L)
    (hb : b.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let W := complexifiedLieSubalgebra b
    let P := (positiveRootSubalgebra aC (complexifiedCartanVector a H)).toSubmodule
    W.toSubmodule = aC.toSubmodule ⊔ P ∧
      ((matrixTracePairing ρ).baseChange ℂ).orthogonal W.toSubmodule = P ∧
      W.normalizer = W := by
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let HC := complexifiedCartanVector a H
  let Q := (matrixTracePairing ρ).baseChange ℂ
  have hs := matrixTracePairing_baseChange_isSymm ρ
  have hright (z : ℂ ⊗[ℝ] L) (hz : ∀ w, Q w z = 0) : z = 0 := by
    by_contra hn
    have h := re_neg_bilinForm_complexified_cartan_conj_pos τ (matrixTracePairing ρ) hpos z hn
    change 0 < (-Q _ z).re at h
    rw [hz, neg_zero, Complex.zero_re] at h
    exact (lt_irrefl _ h)
  have hQ : Q.Nondegenerate := ⟨fun z hz ↦ hright z fun w ↦ (hs.eq w z).trans (hz w), hright⟩
  have hr := complexifiedCartanVector_regular_re_of_rootSpace_eq_weightSpace a H hreg hweight
  have hbC := complexified_borel_eq_cartan_sup_positive_of_rootSpace_eq_weightSpace a hweight
    hweightC H b hb
  refine ⟨hbC, ?_, ?_⟩
  · rw [hbC]
    exact orthogonal_cartan_sup_positive_eq_of_invariant_form aC HC Q hQ hs
      (matrixTracePairing_baseChange_lie_skewAdjoint ρ) hweightC hr
  · have he : complexifiedLieSubalgebra b = nonnegativeRootSubalgebra aC HC := by
      apply LieSubalgebra.toSubmodule_injective
      rw [hbC, nonnegative_rootSubalgebra_eq_cartan_sup_positive aC HC hr]
    rw [he, nonnegativeRootSubalgebra_normalizer_eq_self aC HC hr]

/-- For a regular Cartan element, the zero root space is the entire
generalized zero eigenspace of the adjoint endomorphism. -/
theorem finrank_cartan_eq_natTrailingDegree_ad_of_regular_re
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ f : Module.Dual ℂ a, rootSpace a (f : a → ℂ) ≠ ⊥ →
      (f H).re = 0 → f = 0) :
    Module.finrank ℂ a.toSubmodule = (ad ℂ L (H : L)).charpoly.natTrailingDegree := by
  let D := ad ℂ L (H : L)
  let N := ⨆ μ : ℂ, ⨆ (_ : μ ≠ 0), D.maxGenEigenspace μ
  have hle (f : a → ℂ) :
      (rootSpace a f).toSubmodule ≤ D.maxGenEigenspace (f H) :=
    genWeightSpace_le_genWeightSpaceOf L H f
  have hzero : a.toSubmodule ≤ D.maxGenEigenspace 0 := by
    change a.toLieSubmodule.toSubmodule ≤ D.maxGenEigenspace 0
    simpa only [rootSpace_zero_eq, Pi.zero_apply] using hle 0
  have hspan : a.toSubmodule ⊔ N = ⊤ := by
    have htop : ⨆ f : Weight ℂ a L, (rootSpace a (f : a → ℂ)).toSubmodule = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' ℂ a L]
      rfl
    apply top_unique
    rw [← htop]
    apply iSup_le
    intro f
    by_cases hz : f H = 0
    · have hf0 : (f : Module.Dual ℂ a) = 0 :=
        hreg f f.genWeightSpace_ne_bot' (by
          rw [show (f : Module.Dual ℂ a) H = f H from rfl, hz, Complex.zero_re])
      have he : (f : a → ℂ) = 0 := congrArg (fun g : Module.Dual ℂ a ↦ (g : a → ℂ)) hf0
      rw [he, rootSpace_zero_eq]
      exact le_sup_left
    · have hμ : D.maxGenEigenspace (f H) ≤ N :=
        le_iSup_of_le (f H) (le_iSup (fun _ : f H ≠ 0 ↦ D.maxGenEigenspace (f H)) hz)
      exact (hle f).trans (hμ.trans le_sup_right)
  have hdisj : Disjoint (D.maxGenEigenspace 0) N :=
    D.independent_maxGenEigenspace 0
  have he : D.maxGenEigenspace 0 = a.toSubmodule := by
    apply le_antisymm _ hzero
    intro x hx
    have hx' : x ∈ a.toSubmodule ⊔ N := hspan.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
    have hv' : v ∈ D.maxGenEigenspace 0 := by
      simpa only [add_sub_cancel_left] using (D.maxGenEigenspace 0).sub_mem hx (hzero hu)
    rw [Submodule.disjoint_def.mp hdisj _ hv' hv, add_zero]
    exact hu
  change Module.finrank ℂ a.toSubmodule = D.charpoly.natTrailingDegree
  rw [← he, LinearMap.finrank_maxGenEigenspace_zero_eq]

end Langlands.RealCoveringGroups

end
end

