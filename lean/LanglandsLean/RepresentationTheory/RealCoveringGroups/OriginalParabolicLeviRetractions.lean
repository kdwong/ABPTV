import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiltrationKernelTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringInducingProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeCocharacterFiltrations

/-!
# Levi retractions on the original parabolic subgroups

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

local instance originalLeviOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance originalLeviGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance originalLeviTopology (Q : Grp (Over S)) : TopologicalSpace (pt ⟶ Q.X) :=
  realPointsTopology Q.X.left

set_option backward.isDefEq.respectTransparency false in
/-- The real kernel of the algebraic parabolic projection is homeomorphic
to the kernel of its realization on the actual ambient point subgroups.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem nonempty_homeomorph_originalParabolicRetraction_kernel
    {G : Grp (Over S)} [IsAffine G.X.left]
    (P L : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S)))
    (r : subgroupSchemePoints G P pt →* subgroupSchemePoints G L pt)
    (hr : ∀ x : pt ⟶ (P : Grp (Over S)).X,
      (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom) :
    let pR : (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ (L : Grp (Over S)).X) :=
      ((yonedaGrp.map p).app (op pt)).hom
    Nonempty (pR.ker ≃ₜ r.ker) := by
  intro pR
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let i : (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
  let j : (pt ⟶ (L : Grp (Over S)).X) →* (pt ⟶ G.X) := ((yonedaGrp.map L.arrow).app (op pt)).hom
  have hi : IsClosedEmbedding i := isClosedEmbedding_realPoints_closedImmersion P.arrow.hom.hom
  let e := MonoidHom.ofInjective hi.injective
  let eₜ := e.toEquiv.toHomeomorphOfIsInducing
    (hi.isEmbedding.codRestrict (i.range : Set (pt ⟶ G.X)) (fun x ↦ ⟨x, rfl⟩)).isInducing
  have hcomp (x : pt ⟶ (P : Grp (Over S)).X) : r (e x) = j.rangeRestrict (pR x) := by
    apply Subtype.ext
    change (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) =
      (x ≫ p.hom.hom) ≫ L.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom]
    exact hr x
  have hk (x : pt ⟶ (P : Grp (Over S)).X) : x ∈ pR.ker ↔ eₜ x ∈ r.ker := by
    change pR x = 1 ↔ r (e x) = 1
    rw [hcomp, ← map_one j.rangeRestrict]
    exact ⟨congrArg j.rangeRestrict, fun h ↦
      subgroupSchemePoints_injective G L pt (congrArg Subtype.val h)⟩
  exact ⟨eₜ.subtype hk⟩

set_option backward.isDefEq.respectTransparency false in
/-- The specialization of the original real parabolic is a
continuous retraction onto the original real Levi with simply
connected and locally path-connected kernel.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_originalLinearParabolicLeviRetraction
    {G : Grp (Over S)} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (L : Subobject G) (hL : IsClosedSubgroupScheme G L)
    (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S)))
    (hs : s ≫ P.arrow = L.arrow) (hsp : s ≫ p = 𝟙 (L : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i j : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i j =
        if m i = m j then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i j else 0) :
    let P₀ := subgroupSchemePoints G P pt
    let L₀ := subgroupSchemePoints G L pt
    ∃ (hLP : L₀ ≤ P₀) (r : P₀ →* L₀),
      Continuous r ∧
      (∀ x : pt ⟶ (P : Grp (Over S)).X,
        (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom) ∧
      (∀ l : L₀, r (Subgroup.inclusion hLP l) = l) ∧
      SimplyConnectedSpace r.ker ∧ LocallyPathConnectedSpace r.ker := by
  intro P₀ L₀
  let Q : Grp (Over S) := P
  let T : Grp (Over S) := L
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion L.arrow.hom.hom.left := hL
  let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
  let i : (pt ⟶ Q.X) →* (pt ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
  let j : (pt ⟶ T.X) →* (pt ⟶ G.X) := ((yonedaGrp.map L.arrow).app (op pt)).hom
  let sR : (pt ⟶ T.X) →* (pt ⟶ Q.X) := ((yonedaGrp.map s).app (op pt)).hom
  let pR : (pt ⟶ Q.X) →* (pt ⟶ T.X) := ((yonedaGrp.map p).app (op pt)).hom
  have hi : IsClosedEmbedding i := isClosedEmbedding_realPoints_closedImmersion P.arrow.hom.hom
  have hj : IsClosedEmbedding j := isClosedEmbedding_realPoints_closedImmersion L.arrow.hom.hom
  have hsR (x : pt ⟶ T.X) : i (sR x) = j x := by
    change (x ≫ s.hom.hom) ≫ P.arrow.hom.hom = x ≫ L.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hs]
  have hleft (x : pt ⟶ T.X) : pR (sR x) = x := by
    change (x ≫ s.hom.hom) ≫ p.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp]
    rfl
  have hLP : L₀ ≤ P₀ := by
    rintro y ⟨x, rfl⟩
    exact ⟨sR x, hsR x⟩
  let e : (pt ⟶ Q.X) ≃* P₀ := MonoidHom.ofInjective hi.injective
  let eₜ : (pt ⟶ Q.X) ≃ₜ P₀ :=
    e.toEquiv.toHomeomorphOfIsInducing
      (hi.isEmbedding.codRestrict (P₀ : Set (pt ⟶ G.X)) (fun x ↦ ⟨x, rfl⟩)).isInducing
  let r : P₀ →* L₀ := j.rangeRestrict.comp (pR.comp e.symm.toMonoidHom)
  have hr₀ (x : pt ⟶ Q.X) : r (e x) = j.rangeRestrict (pR x) := by
    change j.rangeRestrict (pR (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have hpR : Continuous pR := continuous_realPoints_postcomp p.hom.hom
  have hjR : Continuous j.rangeRestrict := hj.continuous.subtype_mk _
  have hrc : Continuous r := hjR.comp (hpR.comp eₜ.symm.continuous)
  have hret (x : L₀) : r (Subgroup.inclusion hLP x) = x := by
    rcases x with ⟨y, x, rfl⟩
    have he : Subgroup.inclusion hLP (j.rangeRestrict x) = e (sR x) :=
      Subtype.ext (hsR x).symm
    change r (Subgroup.inclusion hLP (j.rangeRestrict x)) = j.rangeRestrict x
    rw [he, hr₀, hleft]
  have hformula (x : pt ⟶ Q.X) :
      (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom := by
    change (r (e x) : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom
    rw [hr₀]
    change (x ≫ p.hom.hom) ≫ L.arrow.hom.hom = _
    rw [Grp.comp_hom_hom, Category.assoc]
  obtain ⟨ek⟩ := nonempty_homeomorph_originalParabolicRetraction_kernel P L hP p r hformula
  obtain ⟨_, hsim, hloc⟩ := cocharacterFiltration_projection_ker_topology
    f m P hP hpoints c hc T s p hsp hr
  let : SimplyConnectedSpace pR.ker := hsim
  let : LocallyPathConnectedSpace pR.ker := hloc
  let : SimplyConnectedSpace r.ker := ek.symm.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace r.ker := ek.symm.isOpenEmbedding.locallyPathConnectedSpace
  exact ⟨hLP, r, hrc, hformula, hret, inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The algebraic Levi projection gives retractions between the actual
subgroups of the ambient real group and between their full inverse
images in the original double cover.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_originalParabolicLeviRetractions
    {G : Grp (Over S)} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (L : Subobject G) (hL : IsClosedSubgroupScheme G L)
    (s : (L : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (p : (P : Grp (Over S)) ⟶ (L : Grp (Over S)))
    (hs : s ≫ P.arrow = L.arrow) (hsp : s ≫ p = 𝟙 (L : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i j : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i j =
        if m i = m j then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i j else 0)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ G.X) E)
    (hC : IsCoveringMap (C.proj : E → (pt ⟶ G.X))) :
    let P₀ := subgroupSchemePoints G P pt
    let L₀ := subgroupSchemePoints G L pt
    ∃ (hLP : L₀ ≤ P₀) (r : P₀ →* L₀) (R : C.preimage P₀ →* C.preimage L₀),
      Continuous r ∧ Continuous R ∧
      (∀ x : pt ⟶ (P : Grp (Over S)).X,
        (r ⟨x ≫ P.arrow.hom.hom, ⟨x, rfl⟩⟩ : pt ⟶ G.X) = x ≫ (p ≫ L.arrow).hom.hom) ∧
      (∀ l : L₀, r (Subgroup.inclusion hLP l) = l) ∧
      (∀ l : C.preimage L₀, R (Subgroup.inclusion (Subgroup.comap_mono hLP) l) = l) ∧
      ∀ x : C.preimage P₀, C.proj (R x : E) = (r (C.proj.subgroupComap P₀ x) : pt ⟶ G.X) := by
  intro P₀ L₀
  let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
  obtain ⟨hLP, r, hrc, hformula, hret, hsim, hloc⟩ :=
    exists_originalLinearParabolicLeviRetraction f m P hP hpoints c hc L hL s p hs hsp hr
  let := hsim
  let := hloc
  obtain ⟨R, hRc, hcomm, hRret⟩ := exists_preimage_inducing_cartan_projection
    C.proj hC P₀ L₀ hLP r hrc hret
  exact ⟨hLP, r, R, hrc, hRc, hformula, hret, hRret, fun x ↦
    congrArg (fun y : L₀ ↦ (y : pt ⟶ G.X)) (hcomm x)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The compact intersection of the original cocharacter parabolic lies
in the original Levi given by the centralizer of a positive cocharacter
value.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem cocharacterFiltration_compact_le_levi
    (G : Grp (Over S)) [IsAffine G.X.left] (T : Subobject G)
    (hT : IsClosedSubgroupScheme G T) (hsplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (c : 𝔾ₘ RR ⟶ (T : Grp (Over S)))
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap (c ≫ T.arrow) u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (u : ℝˣ) (hu : 1 < (u : ℝ)) :
    cocharacterFiltrationAlgebraPoints f m ℝ ⊓ cartanFixedSubgroup θ ≤
      subgroupSchemePoints G (algebraicRealPointCentralizer G (cocharacterRealMap (c ≫ T.arrow) u)) pt := by
  rw [← borelThetaIntersection_cocharacterFiltration_eq_centralizer
    G T hT hsplit ϑ hϑ θ hreal hstable f m c hc u hu]
  rintro x ⟨hx, hfixed⟩
  exact ⟨hx, ⟨x, hx, hfixed⟩⟩

end Langlands.RealCoveringGroups
