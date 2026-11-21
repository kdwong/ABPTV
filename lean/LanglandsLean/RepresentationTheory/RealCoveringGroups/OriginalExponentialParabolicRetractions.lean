import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicLeviRetractions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer

/-!
# Retractions onto the exponential Levi subgroups

Home entry: §8, the normalized inducing action from a Levi subgroup.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme TauCeti Topology
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ

attribute [local instance] originalLeviOver originalLeviGrpObj originalLeviTopology

section ExponentialLevi

open scoped ContDiff Manifold

local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance originalLeviSmooth (Q : Grp (Over S)) [h : Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := h
local instance originalLeviCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance originalLeviLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left

local instance originalExponentialLeviT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- For the original exponential Levi of a vector in the split torus,
the cocharacter parabolic and its covering preimage retract onto the
original Levi subgroups. Their compact intersections lie in those
Levi subgroups.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_originalExponentialParabolicLeviRetractions
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
    (hsplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt)
    [CompactSpace (cartanFixedSubgroup θ)]
    (H : Tangent G)
    (hH : H ∈ (LieGroups.homLieDifferential (I := Chart (T : Grp (Over S))) (J := Chart G)
      (show (pt ⟶ (T : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map T.arrow).app (op pt)).hom)).toLinearMap.range)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (hC : IsCoveringMap (C.proj : E → (pt ⟶ G.X))) :
    let L := algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
    let L₀ := subgroupSchemePoints G L pt
    let K := cartanFixedSubgroup θ
    ∃ (n : ℕ) (f : G ⟶ GeneralLinear.groupScheme ℝ n) (w : Fin n → ℝ) (m : Fin n → ℤ)
      (c : 𝔾ₘ RR ⟶ (T : Grp (Over S))) (P : Subobject G),
      IsClosedImmersion f.hom.hom.left ∧ IsClosedSubgroupScheme G P ∧
      (∀ i k, m i < m k ↔ w i < w k) ∧
      (∀ t : ℝ, (generalLinearRealPointHom G.X.left n f
        (show pt ⟶ G.X from lieGroupExp (I := Chart G) (t • H)) : Matrix (Fin n) (Fin n) ℝ) =
          Matrix.diagonal (fun i ↦ Real.exp (t * w i))) ∧
      (∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ T.arrow) u) :
        Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ))) ∧
      (∀ (B : Type) [CommRing B] [Algebra ℝ B],
        subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B) ∧
      let P₀ := subgroupSchemePoints G P pt
      ∃ (hLP : L₀ ≤ P₀) (r : P₀ →* L₀) (R : C.preimage P₀ →* C.preimage L₀)
        (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S))),
        P₀ ⊓ K ≤ L₀ ∧ C.preimage P₀ ⊓ C.preimage K ≤ C.preimage L₀ ∧
        Continuous r ∧ Continuous R ∧
        (∀ x : pt ⟶ (P : Grp (Over S)).X,
          (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom) ∧
        (∀ l : L₀, r (Subgroup.inclusion hLP l) = l) ∧
        (∀ l : C.preimage L₀, R (Subgroup.inclusion (Subgroup.comap_mono hLP) l) = l) ∧
        ∀ x : C.preimage P₀, C.proj (R x : E) = (r (C.proj.subgroupComap P₀ x) : pt ⟶ G.X) := by
  intro L L₀ K
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  obtain ⟨n, f, w, m, c, hf, hm, hline, hc, hcentral⟩ :=
    exists_ordered_diagonal_cocharacter_algebraicCentralizer_exp T.arrow hsplit H hH
  let : IsClosedImmersion f.hom.hom.left := hf
  obtain ⟨P, hP, hpoints⟩ := exists_closedSubgroup_cocharacterFiltration f m
  obtain ⟨q, _, hq⟩ := exists_cocharacterFiltrationSchemeRetraction f m P hP hpoints (c ≫ T.arrow) hc
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  have hLu : algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ T.arrow) u) = L := by
    change _ = algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
    exact hcentral u hu
  have hsplitP := exists_cocharacterFiltrationCentralizerSplitting f m P hP hpoints
    (c ≫ T.arrow) u hu (hc u) q hq
  dsimp only at hsplitP
  rw [hLu] at hsplitP
  obtain ⟨s, p, hs, hps, hsp, _⟩ := hsplitP
  have hL : IsClosedSubgroupScheme G L :=
    isClosedSubgroupScheme_algebraicRealPointCentralizer G (lieGroupExp (I := Chart G) H)
  obtain ⟨hLP, r, R, hrc, hRc, hr, hret, hRret, hproj⟩ :=
    exists_originalParabolicLeviRetractions f m P hP hpoints (c ≫ T.arrow) hc L hL
      s p hs hsp (by simpa only [hps] using hq) C hC
  have hCL : subgroupSchemePoints G P pt ⊓ K ≤ L₀ := by
    rw [hpoints ℝ]
    have h := cocharacterFiltration_compact_le_levi G T hT hsplit ϑ hϑ θ hreal hstable f m c hc u hu
    rwa [hLu] at h
  have hCcover : C.preimage (subgroupSchemePoints G P pt) ⊓ C.preimage K ≤ C.preimage L₀ := by
    change (subgroupSchemePoints G P pt).comap C.proj ⊓ K.comap C.proj ≤ L₀.comap C.proj
    rw [← Subgroup.comap_inf]
    exact Subgroup.comap_mono hCL
  exact ⟨n, f, w, m, c, P, hf, hP, hm, hline, hc, hpoints, hLP, r, R, p, hCL, hCcover,
    hrc, hRc, hr, hret, hRret, hproj⟩

end ExponentialLevi

end Langlands.RealCoveringGroups
