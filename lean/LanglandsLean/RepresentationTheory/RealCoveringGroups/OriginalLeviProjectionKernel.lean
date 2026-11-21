import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicLeviRetractions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicKernelInBorel

/-! # The kernel of the original Levi projection in the Borel -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.Tori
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The kernel of the original real parabolic retraction is contractible
and lies in the original Borel under the dominant-root and algebraic
specialization conditions for that retraction.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem originalLeviProjectionKernel_topology_and_le_borel
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsKilling ℝ (Tangent G)]
    (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (Tangent G)] (ν : a →ₗ[ℝ] ℂ)
    (b : (IsKilling.rootSystem a).Base)
    (hdom : ∀ α ∈ b.support, 0 ≤ (ν (IsKilling.coroot α.1)).im)
    (B N : Subobject G) (hNB : N ≤ B)
    [IsAffine (N : Grp (Over S)).X.left] [Smooth (N : Grp (Over S)).X.hom]
    (hN : ∀ α : a.root, b.IsPos α → (rootSpace a α.1).toSubmodule ≤
      (LieGroups.homLieDifferential (I := Chart (N : Grp (Over S))) (J := Chart G)
        (show (pt ⟶ (N : Grp (Over S)).X) →* (pt ⟶ G.X) from
          ((yonedaGrp.map N.arrow).app (op pt)).hom)).toLinearMap.range)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (w : Fin n → ℝ) (hm : ∀ i k, m i < m k ↔ w i < w k)
    (hmat : ∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
      (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • (imaginaryParameterElement a ν : Tangent G))) :
        Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i ↦ Real.exp (t * w i)))
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (D : Type) [CommRing D] [Algebra ℝ D],
      subgroupSchemePoints G P (specOver ℝ D) = cocharacterFiltrationAlgebraPoints f m D)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (L : Subobject G) (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S))) (hsp : s ≫ p = 𝟙 (L : Grp (Over S)))
    (hr : ∀ (D : Type) [CommRing D] [Algebra ℝ D]
      (x : specOver ℝ D ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n D f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
        if m i = m k then
          (generalLinearPointHom G.X.left n D f (x ≫ P.arrow.hom.hom)) i k else 0)
    (r : subgroupSchemePoints G P pt →* subgroupSchemePoints G L pt)
    (hr₀ : ∀ x : pt ⟶ (P : Grp (Over S)).X,
      (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom) :
    ContractibleSpace r.ker ∧ ConnectedSpace r.ker ∧
      ∀ x : r.ker, ((x : subgroupSchemePoints G P pt) : pt ⟶ G.X) ∈ subgroupSchemePoints G B pt := by
  let C := (L : Grp (Over S))
  let pR : (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ C.X) := ((yonedaGrp.map p).app (op pt)).hom
  obtain ⟨e⟩ := nonempty_homeomorph_originalParabolicRetraction_kernel P L hP p r hr₀
  have hp := cocharacterFiltration_projection_ker_topology f m P hP hpoints c hc C s p hsp hr
  let : ContractibleSpace pR.ker := hp.1
  let : ContractibleSpace r.ker := e.symm.contractibleSpace
  have hker := originalLeviRetraction_ker_le_borelRadical a ν b hdom N hN f m w hm hmat
    P hP hpoints c hc L s p hr r hr₀
  exact ⟨inferInstance, inferInstance, fun x ↦ subgroupSchemePoints_mono G hNB pt (hker x x.property)⟩

end Langlands.RealCoveringGroups
