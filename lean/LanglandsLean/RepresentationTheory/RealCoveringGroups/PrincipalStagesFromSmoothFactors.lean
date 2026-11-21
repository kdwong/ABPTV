import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalStagesRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalStagesCompactComparison

/-! # Compact induction in stages for the ambient and Levi subgroup inclusions -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {G EG HG EB HB EK HK EL HL ED HD EM HM V : Type*}
  [Group G] [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  [NormedAddCommGroup ED] [NormedSpace ℝ ED] [TopologicalSpace HD]
  {ID : ModelWithCorners ℝ ED HD}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 12000 in
/-- The smooth factorizations on the ambient group and the Levi give
the compact comparison in stages with evaluation at the Levi identity.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_principalStagesCompact_of_smooth_factors
    (P L K : Subgroup G) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    [ChartedSpace HK K] [LieGroup IK ∞ K] [ChartedSpace HL L] [LieGroup IL ∞ L]
    [ChartedSpace HM ↥(K.comap L.subtype)] [LieGroup IM ∞ ↥(K.comap L.subtype)]
    (p : P →* L) (hp : ∀ l : L, p (Subgroup.inclusion hLP l) = l)
    (D : Subgroup L) [ChartedSpace HB ↥(D.comap p)] [ChartedSpace HD D]
    (χ : P →* ℂˣ) (σ : Representation ℂ D V)
    (hχ : ∀ m : K.comap L.subtype, χ (Subgroup.inclusion hLP (m : L)) = 1)
    (hu : ContMDiff IK IG ∞ (K.subtype : K → G))
    (huL : ContMDiff IM IL ∞ ((K.comap L.subtype).subtype : ↥(K.comap L.subtype) → L))
    (ha : ContMDiff IM IK ∞ (L.subtype.subgroupComap K : ↥(K.comap L.subtype) → K))
    (b : G → ↥(D.comap p)) (k : G → K)
    (hBK : ∀ g, ((b g : P) : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσB : ContMDiff (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun x : ↥(D.comap p) × V ↦
        scalarCharacterTwist (χ.comp (D.comap p).subtype) (σ.comp (p.subgroupComap D))
          x.1 x.2))
    (d : L → D) (m : L → ↥(K.comap L.subtype))
    (hDM : ∀ l, (d l : L) * (m l : L) = l)
    (hd : ContMDiff IL ID ∞ d) (hm : ContMDiff IL IM ∞ m)
    (hσ : ContMDiff (ID.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun x : D × V ↦ σ x.1 x.2)) :
    let M := K.comap L.subtype
    let B := D.comap p
    let a := L.subtype.subgroupComap K
    let j := P.subtype.comp B.subtype
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    let F := smoothFiniteCoinducedSubrepresentation IG K.subtype j σB
    let U := smoothFiniteCoinducedSubrepresentation IL M.subtype D.subtype σ
    let _ : AddCommGroup U.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV D.subtype σ) U.toSubmodule
    let _ : AddCommGroup (coindV a U.toRepresentation) :=
      Submodule.addCommGroup (R := ℂ) (M := K → U.toSubmodule) (coindV a U.toRepresentation)
    let T := smoothLocallyFinitePart IK (coind a U.toRepresentation)
    let _ : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV a U.toRepresentation) T.toSubmodule
    ∃ E : Representation.Equiv T.toRepresentation F.toRepresentation,
      ∀ (v : T.toSubmodule) (t : K), (E v).val.val (t : G) = (v.val.val t).val.val 1 := by
  have ambient := exists_equiv_ambientPrincipalStagesRestriction
    (IG := IG) (IB := IB) (IK := IK) P L K hLP hPK p hp D χ σ hχ hu b k hBK hb hk hσB
  have levi := exists_equiv_leviPrincipalStagesRestriction (IL := IL) (ID := ID) (IM := IM)
    D (K.comap L.subtype) σ huL
    d m hDM hd hm hσ
  intro M B a j σB F U _ _ T _
  obtain ⟨eG, heG⟩ := ambient
  obtain ⟨eL, heL⟩ := levi
  exact exists_equiv_principalStagesCompact (IG := IG) (IL := IL) (IK := IK) (IM := IM)
    P.subtype p K.subtype D M a ha χ σ eL eG heL heG

end Langlands.RealCoveringGroups
