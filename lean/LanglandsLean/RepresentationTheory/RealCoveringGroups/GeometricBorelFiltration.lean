import LanglandsLean.RepresentationTheory.RealCoveringGroups.RegularCartanFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SolvableCartanRoots

/-!
# The original geometric Borel as an ordered cocharacter filtration

The original inclusion differentials and integrated rank-one family
determine a regular Cartan direction. Geometric maximality identifies the
resulting solvable filtration with the original Borel, retaining its
projection and section to the original split torus.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] kernelOver kernelGrpObj kernelTopology kernelSmooth kernelCharts
  kernelLieGroup kernelT2 kernelMinSmoothness kernelFiniteDimensional

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)
local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance geometricBorelFiltrationAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

set_option backward.isDefEq.respectTransparency false in
private theorem realGroupHom_smooth {A G : Grp (Over S)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (j : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map j).app (op pt)).hom) := by
  let k := j.hom.hom.left
  let : k.IsOver S := ⟨j.hom.hom.w⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom j.hom.hom
    infer_instance
  exact contMDiff_realPointsMap A.X.left k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The original geometric Borel is an ordered cocharacter filtration
with specialization split by its projection onto the original split torus.
The positive Cartan direction and the Borel differential image are derived
from the integrated rank-one family.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem exists_geometricBorel_filtration_splitTorus_projection
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    [HasCentralRadical ℝ (Tangent G)]
    (B T : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (hBclosed : IsClosedSubgroupScheme G B)
    [Smooth (B : Grp (Over S)).X.hom] [GeometricallyConnected (B : Grp (Over S)).X.hom]
    (hT : IsClosedSubgroupScheme G T) (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) :
    let A := (T : Grp (Over S))
    let C := (B : Grp (Over S))
    let : IsClosedImmersion T.arrow.hom.hom.left := hT
    let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
    let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
    let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
    let : Smooth A.X.hom := hSplit.smooth
    ∀ (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a (Tangent G)],
      (LieGroups.homLieDifferential (I := Chart A) (J := Chart G)
        (show (pt ⟶ A.X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range = a.toSubmodule →
      ∀ (f : a.root → S₂ →* (pt ⟶ G.X))
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent G),
        (∀ α, ContMDiff I₂ (Chart G) ∞ (f α)) → (∀ α, f α ≠ 1) →
        (∀ α (X : GroupLieAlgebra I₂ S₂),
          LieGroups.homLieDifferential (I := I₂) (J := Chart G) (f α) X =
            φ α (sl2TangentLieEquiv X)) →
        (∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ)) →
        (∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ))) →
        ∃ H : a, (∀ α : a.root, α.1 H ≠ 0) ∧
          ∃ (n : ℕ) (ρ : G ⟶ GeneralLinear.groupScheme ℝ n)
            (w : Fin n → ℝ) (m : Fin n → ℤ) (c : 𝔾ₘ RR ⟶ A)
            (s : A ⟶ C) (p : C ⟶ A),
            IsClosedImmersion ρ.hom.hom.left ∧
            (∀ i k, m i < m k ↔ w i < w k) ∧
            (∀ t : ℝ, (generalLinearRealPointHom G.X.left n ρ
              (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (H : Tangent G))) :
                Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ Real.exp (t * w i))) ∧
            (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n ρ
              (cocharacterRealMap (c ≫ T.arrow) u) : Matrix (Fin n) (Fin n) ℝ) =
                Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
            (∀ (D : Type) [CommRing D] [Algebra ℝ D],
              subgroupSchemePoints G B (specOver ℝ D) =
                cocharacterFiltrationAlgebraPoints ρ m D) ∧
            s ≫ B.arrow = T.arrow ∧ s ≫ p = 𝟙 A ∧
            (∀ (D : Type) [CommRing D] [Algebra ℝ D]
              (x : specOver ℝ D ⟶ C.X) (i k : Fin n),
              (generalLinearPointHom G.X.left n D ρ
                (x ≫ ((p ≫ s) ≫ B.arrow).hom.hom)) i k =
                  if m i = m k then
                    (generalLinearPointHom G.X.left n D ρ (x ≫ B.arrow.hom.hom)) i k else 0) ∧
            (LieGroups.homLieDifferential (I := Chart C) (J := Chart G)
              (show (pt ⟶ C.X) →* (pt ⟶ G.X) from
                ((yonedaGrp.map B.arrow).app (op pt)).hom)).toLinearMap.range =
              a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
                (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
  dsimp only
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  intro a _ _ ha f φ hf hfn hφ hE hF
  let jT : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let jB : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  let k := Subobject.ofLE T B hTB
  let kR : (pt ⟶ A.X) →* (pt ⟶ C.X) := ((yonedaGrp.map k).app (op pt)).hom
  have hks := realGroupHom_smooth k
  have hjs := realGroupHom_smooth B.arrow
  have hcomp : jB.comp kR = jT := by
    apply MonoidHom.ext
    intro x
    change (x ≫ k.hom.hom) ≫ B.arrow.hom.hom = x ≫ T.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, Subobject.ofLE_arrow]
  have hcontain : a.toSubmodule ≤
      (LieGroups.homLieDifferential (I := Chart C) (J := Chart G) jB).toLinearMap.range := by
    intro X hX
    have hXT : X ∈
        (LieGroups.homLieDifferential (I := Chart A) (J := Chart G) jT).toLinearMap.range :=
      ha.symm ▸ hX
    obtain ⟨v, hv⟩ := hXT
    have hd := LieGroups.homLieDifferential_comp
      (I := Chart A) (J := Chart C) (L := Chart G) kR jB hks hjs
    rw [hcomp] at hd
    have hdv := congrArg (fun D : Model A →L[ℝ] Model G ↦ D v) hd
    exact ⟨LieGroups.homLieDifferential (I := Chart A) (J := Chart C) kR v, hdv.symm.trans hv⟩
  let : Group.IsSolvable (pt ⟶ C.X) := isSolvable_realPoints_of_geometricBorel G B hB
  obtain ⟨H, hreg, hBpos⟩ := exists_regular_cartan_differential_range_le_positiveRootSpaces
    a f hf hfn φ hφ hE hF jB hjs hcontain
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
  let : Smooth (U : Grp (Over S)).X.hom :=
    specializationKernel_smooth ρ m P hP hPpts (p ≫ s) hr
  have hPimage := filtration_realDifferential_range_eq_cartan_sup_positiveRootSpaces
    a H ρ m w hm hmat P hP hPpts T.arrow s p hsp hs ha hr U rfl
  have hBP : B ≤ P := by
    apply subgroupScheme_le_of_realDifferential_range_le B P hP
    rw [hPimage]
    exact hBpos
  have heq : B = P := eq_geometricBorel_of_le_of_isSolvable_complexPoints
    G B P hB hBclosed hP (hsolv ℂ) hBP
  subst P
  exact ⟨H, hreg, n, ρ, w, m, c, s, p, hρ, hm, hmat, hc, hPpts, hs, hsp, hr, hPimage⟩

end Langlands.RealCoveringGroups
