import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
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

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra

open scoped RealGroupPoints
attribute [local instance] finiteDimensionalGroupLieAlgebra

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

end Langlands.RealCoveringGroups

end
end
