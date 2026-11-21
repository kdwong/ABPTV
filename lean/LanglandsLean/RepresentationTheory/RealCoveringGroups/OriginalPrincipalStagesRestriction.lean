import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalStagesCompactData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong

/-! # Restriction of the two principal series to their compact realizations -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {G EG HG V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The ambient compact restriction has exactly the Levi Borel coefficient
on the common compact inducing subgroup.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_ambientPrincipalStagesRestriction
    {EB HB EK HK : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK}
    (P L K : Subgroup G) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    (p : P →* L) (hp : ∀ l : L, p (Subgroup.inclusion hLP l) = l)
    (D : Subgroup L) [ChartedSpace HB ↥(D.comap p)]
    (χ : P →* ℂˣ) (σ : Representation ℂ D V)
    (hχ : ∀ m : K.comap L.subtype, χ (Subgroup.inclusion hLP (m : L)) = 1)
    (hu : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → ↥(D.comap p)) (k : G → K)
    (hBK : ∀ g, ((b g : P) : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun x : ↥(D.comap p) × V ↦
        scalarCharacterTwist (χ.comp (D.comap p).subtype) (σ.comp (p.subgroupComap D))
          x.1 x.2)) :
    let M := K.comap L.subtype
    let N := D.comap M.subtype
    let B := D.comap p
    let a := L.subtype.subgroupComap K
    let j := P.subtype.comp B.subtype
    let i := a.comp N.subtype
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let τ := σ.comp (M.subtype.subgroupComap D)
    let F := smoothFiniteCoinducedSubrepresentation IG K.subtype j σB
    let U := smoothLocallyFinitePart IK (coind i τ)
    ∃ e : Representation.Equiv F.toRepresentation U.toRepresentation,
      ∀ (f : F.toSubmodule) (v : K), (e f).val.val v = f.val.val (v : G) := by
  intro M N B a j i σB τ F U
  obtain ⟨r, hr, hinter, hτ⟩ := exists_leviStageCompactIntersection P L K hLP hPK p hp D σ χ hχ
  have hR (τ' : Representation ℂ N V) (h : σB.comp r = τ') :
      let U' := smoothLocallyFinitePart IK (coind i τ')
      ∃ e : Representation.Equiv F.toRepresentation U'.toRepresentation,
        ∀ (f : F.toSubmodule) (v : K), (e f).val.val v = f.val.val (v : G) := by
    subst τ'
    obtain ⟨e, he⟩ := exists_equiv_smoothCompactRestrictionAlong j K.subtype i r σB hr hinter
      hu b k hBK hb hk hσ
    exact ⟨e, he⟩
  exact hR τ hτ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Restriction of the Levi principal series is the compact restriction with
the coefficient on the Levi Borel–compact intersection.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_leviPrincipalStagesRestriction
    {L EL HL ED HD EM HM : Type*} [Group L] [TopologicalSpace L]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
    {ID : ModelWithCorners ℝ ED HD}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM}
    (D M : Subgroup L) [ChartedSpace HD D] [ChartedSpace HM M] [LieGroup IM ∞ M]
    (σ : Representation ℂ D V) (hu : ContMDiff IM IL ∞ (M.subtype : M → L))
    (d : L → D) (m : L → M) (hDM : ∀ l, (d l : L) * (m l : L) = l)
    (hd : ContMDiff IL ID ∞ d) (hm : ContMDiff IL IM ∞ m)
    (hσ : ContMDiff (ID.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun x : D × V ↦ σ x.1 x.2)) :
    let N := D.comap M.subtype
    let F := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let U := smoothLocallyFinitePart IM (coind N.subtype (σ.comp (M.subtype.subgroupComap D)))
    ∃ e : Representation.Equiv F.toRepresentation U.toRepresentation,
      ∀ (f : F.toSubmodule) (v : M), (e f).val.val v = f.val.val (v : L) := by
  intro N F U
  let r := M.subtype.subgroupComap D
  have hinter (x : D) (y : M) (h : (x : L) = (y : L)) :
      ∃ c : N, r c = x ∧ N.subtype c = y := by
    have hy : y ∈ N := by
      change (y : L) ∈ D
      rw [← h]
      exact x.property
    let c : N := ⟨y, hy⟩
    exact ⟨c, Subtype.ext h.symm, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_smoothCompactRestrictionAlong D.subtype M.subtype N.subtype r σ
    (fun _ ↦ rfl) hinter hu d m hDM hd hm hσ
  exact ⟨e, he⟩

end Langlands.RealCoveringGroups
