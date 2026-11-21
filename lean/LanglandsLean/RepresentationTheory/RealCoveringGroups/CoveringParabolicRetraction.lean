import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringFiniteCartanProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiltrationKernelTopology

/-!
# Lifting the Levi retraction through the original double cover

Home entry: `unitary_shimura.normalized_parabolic_inducing_action`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti Topology
open CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

/-- A continuous retraction onto a subgroup with simply connected,
locally path-connected kernel lifts to a continuous retraction onto the
full inverse image of the subgroup in the original covering group.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_coveringLeviRetraction
    {P E : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover P E)
    (hC : IsCoveringMap (C.proj : E → P))
    (L : Subgroup P) (r : P →* L) (hr : Continuous r) (hret : r.comp L.subtype = MonoidHom.id L)
    [SimplyConnectedSpace r.ker] [LocallyPathConnectedSpace r.ker] :
    ∃ R : E →* C.preimage L, Continuous R ∧
      R.comp (C.preimage L).subtype = MonoidHom.id (C.preimage L) ∧
      (C.proj.subgroupComap L).comp R = r.comp C.proj := by
  obtain ⟨_, R, _, _, hR, hproj, hfix, _, _⟩ :=
    exists_covering_finiteCartan_projection C.proj hC L r hr (DFunLike.congr_fun hret)
  exact ⟨R, hR, MonoidHom.ext hfix, MonoidHom.ext hproj⟩

section CocharacterProjection

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ

local instance coveringFiltrationOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance coveringFiltrationGrpObj (Q : Grp (Over S)) :
    GrpObj (Q.X.left.asOver S) := Q.grp
local instance coveringFiltrationTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The original cocharacter projection retracts onto the image of the
real Levi section. Its lift to the covering parabolic retracts onto the
full inverse image of that Levi.

Blueprint: unitary_shimura.normalized_parabolic_inducing_action
-/
theorem exists_coveringLeviRetraction_of_cocharacterFiltration
    {G : Grp (Over S)} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left] (m : Fin n → ℤ)
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (L : Grp (Over S)) (s : L ⟶ (P : Grp (Over S))) (p : (P : Grp (Over S)) ⟶ L)
    (hsp : s ≫ p = 𝟙 L)
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
      (generalLinearPointHom G.X.left n B f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i k =
        if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0)
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (pt ⟶ (P : Grp (Over S)).X) E)
    (hC : IsCoveringMap (C.proj : E → (pt ⟶ (P : Grp (Over S)).X))) :
    let sR : (pt ⟶ L.X) →* (pt ⟶ (P : Grp (Over S)).X) := ((yonedaGrp.map s).app (op pt)).hom
    let pR : (pt ⟶ (P : Grp (Over S)).X) →* (pt ⟶ L.X) := ((yonedaGrp.map p).app (op pt)).hom
    ∃ (r : (pt ⟶ (P : Grp (Over S)).X) →* sR.range) (R : E →* C.preimage sR.range),
      Continuous r ∧ Continuous R ∧
      sR.range.subtype.comp r = sR.comp pR ∧
      R.comp (C.preimage sR.range).subtype = MonoidHom.id (C.preimage sR.range) ∧
      (C.proj.subgroupComap sR.range).comp R = r.comp C.proj := by
  intro sR pR
  let K : Grp (Over S) := P
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsTopologicalGroup (pt ⟶ K.X) := realPoints_isTopologicalGroup (G := K.X.left)
  have hleft (x : pt ⟶ L.X) : pR (sR x) = x := by
    change (x ≫ s.hom.hom) ≫ p.hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, hsp]
    rfl
  let r := (sR.comp pR).codRestrict sR.range fun x ↦ ⟨pR x, rfl⟩
  have hret : r.comp sR.range.subtype = MonoidHom.id sR.range := by
    apply MonoidHom.ext
    rintro ⟨x, y, rfl⟩
    apply Subtype.ext
    change sR (pR (sR y)) = sR y
    rw [hleft]
  have hpR : Continuous pR := continuous_realPoints_postcomp p.hom.hom
  have hsR : Continuous sR := continuous_realPoints_postcomp s.hom.hom
  have hrc : Continuous r := (hsR.comp hpR).subtype_mk _
  have hker : r.ker = pR.ker := by
    rw [← MonoidHom.ker_comp_of_injective r sR.range.subtype Subtype.val_injective]
    change (sR.comp pR).ker = pR.ker
    exact MonoidHom.ker_comp_of_injective pR sR (Function.LeftInverse.injective hleft)
  obtain ⟨_, hsim, hloc⟩ := cocharacterFiltration_projection_ker_topology
    f m P hP hpoints c hc L s p hsp hr
  let : SimplyConnectedSpace r.ker := hker.symm ▸ hsim
  let : LocallyPathConnectedSpace r.ker := hker.symm ▸ hloc
  obtain ⟨R, hR, hRret, hRproj⟩ := exists_coveringLeviRetraction C hC sR.range r hrc hret
  exact ⟨r, R, hrc, hR, rfl, hRret, hRproj⟩

end CocharacterProjection

end Langlands.RealCoveringGroups
