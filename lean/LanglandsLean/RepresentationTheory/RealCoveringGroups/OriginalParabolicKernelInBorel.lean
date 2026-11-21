import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationKernelLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiltrationKernelTopology

/-!
# The original parabolic kernel in the Borel radical
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.Tori LieAlgebra LieModule
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

private abbrev kernelRealMap {J G : Grp (Over S)} (f : J ⟶ G) :
    (pt ⟶ J.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- For a dominant imaginary parameter, the kernel of the original
real parabolic projection lies in the original Borel radical, provided
the radical contains the positive root spaces in its tangent image.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem originalLeviRetraction_ker_le_borelRadical
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [LieAlgebra.IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (b : (LieAlgebra.IsKilling.rootSystem a).Base)
    (hdom : ∀ α ∈ b.support, 0 ≤ (ν (LieAlgebra.IsKilling.coroot α.1)).im)
    (N : Subobject G) [IsAffine (N : Grp (Over S)).X.left] [Smooth (N : Grp (Over S)).X.hom]
    (hN : ∀ α : a.root, b.IsPos α → (rootSpace a α.1).toSubmodule ≤
      (LieGroups.homLieDifferential (I := Chart (N : Grp (Over S))) (J := Chart G)
        (kernelRealMap N.arrow)).toLinearMap.range)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (imaginaryParameterElement a ν : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (L : Subobject G)
    (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S))) (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    (r₀ : subgroupSchemePoints G P pt →* subgroupSchemePoints G L pt)
    (hr₀ : ∀ x : pt ⟶ (P : Grp (Over S)).X,
      (r₀ ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom) :
    ∀ x ∈ r₀.ker, (x : pt ⟶ G.X) ∈ subgroupSchemePoints G N pt := by
  let Q : Grp (Over S) := P
  let r := p ≫ s
  let U := equalizerSubobject r (0 : Q ⟶ Q)
  let J : Grp (Over S) := U
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  obtain ⟨⟨hU, hunip⟩, _⟩ := specializationKernel_isSmoothConnectedNormalUnipotentSubgroup
    f m P hP hpoints c hc r hr
  let : IsClosedImmersion U.arrow.hom.hom.left := hU.1
  let : Smooth J.X.hom := hU.2.1
  let : IsAffine J.X.left := isAffine_of_isAffineHom
    (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  let fU := (U.arrow ≫ P.arrow) ≫ f
  let : IsClosedImmersion fU.hom.hom.left := by
    change IsClosedImmersion ((U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left) ≫ f.hom.hom.left)
    infer_instance
  obtain ⟨log, _, _, hexp⟩ := exists_smooth_logarithm_of_unipotent hunip fU
  let i := kernelRealMap (U.arrow ≫ P.arrow)
  let j := kernelRealMap N.arrow
  let di := LieGroups.homLieDifferential (I := Chart J) (J := Chart G) i
  let dj := LieGroups.homLieDifferential (I := Chart (N : Grp (Over S))) (J := Chart G) j
  have hiRange : di.toLinearMap.range =
      ⨆ α : {α : a.root // 0 < (ν (LieAlgebra.IsKilling.coroot α.1)).im},
        (rootSpace a α.1.1).toSubmodule :=
    specializationKernel_realDifferential_range_eq_iSup_positiveRootSpace a ν f m w hm hmat P hP
      hpoints r hr U rfl
  have hle : di.toLinearMap.range ≤ dj.toLinearMap.range := by
    rw [hiRange]
    refine iSup_le fun α ↦ hN α.1 ?_
    rcases (imaginaryParameter_coroot_nonneg_iff_positive_or_vanishing_span a ν b hdom α.1).mp
        α.property.le with hpos | hzero
    · exact hpos
    · exact (α.property.ne' ((coroot_mem_span_vanishing_simple_iff b ν hdom α.1).mp hzero)).elim
  have hi : ContMDiff (Chart J) (Chart G) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i
      (continuous_realPoints_postcomp (U.arrow ≫ P.arrow).hom.hom)
  have hj : ContMDiff (Chart (N : Grp (Over S))) (Chart G) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j
      (continuous_realPoints_postcomp N.arrow.hom.hom)
  have hiN (u : pt ⟶ J.X) : i u ∈ subgroupSchemePoints G N pt := by
    obtain ⟨Y, hY⟩ := hle (show di (log u) ∈ di.toLinearMap.range from ⟨log u, rfl⟩)
    let y : pt ⟶ (N : Grp (Over S)).X := lieGroupExp (I := Chart (N : Grp (Over S))) Y
    refine ⟨y, ?_⟩
    change j y = i u
    calc
      j y = lieGroupExp (I := Chart G) (dj Y) := lieGroupExp_naturality j hj Y
      _ = lieGroupExp (I := Chart G) (di (log u)) :=
        congrArg (fun X : Tangent G ↦ lieGroupExp (I := Chart G) X) (show dj Y = di (log u) from hY)
      _ = i (lieGroupExp (I := Chart J) (log u)) := (lieGroupExp_naturality i hi (log u)).symm
      _ = i u := congrArg i (hexp u)
  intro x hx
  obtain ⟨y, hy⟩ := x.property
  have he : (⟨y ≫ P.arrow.hom.hom, ⟨y, rfl⟩⟩ : subgroupSchemePoints G P pt) = x :=
    Subtype.ext hy
  have hp₁ : kernelRealMap p y = 1 := by
    apply subgroupSchemePoints_injective G L pt
    have h := hr₀ y
    rw [he, show r₀ x = 1 from hx] at h
    change (1 : pt ⟶ G.X) = y ≫ (p ≫ L.arrow).hom.hom at h
    change (y ≫ p.hom.hom) ≫ L.arrow.hom.hom = kernelRealMap L.arrow 1
    rw [map_one, Category.assoc, ← Grp.comp_hom_hom]
    exact h.symm
  have hyU : y ∈ subgroupSchemePoints Q U pt := by
    rw [mem_subgroupSchemePoints_equalizer_iff]
    have hz : y ≫ (0 : Q ⟶ Q).hom.hom = 1 := by
      change y ≫ (toUnit _ ≫ η) = 1
      rw [comp_toUnit_assoc]
      rfl
    rw [hz]
    change y ≫ (p ≫ s).hom.hom = 1
    rw [Grp.comp_hom_hom, ← Category.assoc]
    change kernelRealMap s (kernelRealMap p y) = 1
    rw [hp₁, map_one]
  obtain ⟨u, hu⟩ := hyU
  change u ≫ U.arrow.hom.hom = y at hu
  change y ≫ P.arrow.hom.hom = (x : pt ⟶ G.X) at hy
  have hux : i u = (x : pt ⟶ G.X) := by
    change u ≫ (U.arrow ≫ P.arrow).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, hu]
    exact hy
  exact hux ▸ hiN u

end Langlands.RealCoveringGroups
