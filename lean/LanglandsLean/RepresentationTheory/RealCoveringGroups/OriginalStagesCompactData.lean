import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-! # The compact restriction data for the original Levi retraction -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The compact intersection for the inverse-image Borel is parametrized
by the Levi Borel–compact intersection. Its coefficient is the restricted
Levi coefficient when the intermediate character is trivial on the
compact subgroup.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_leviStageCompactIntersection
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (P L K : Subgroup G) (hLP : L ≤ P) (hPK : P ⊓ K ≤ L)
    (p : P →* L) (hp : ∀ l : L, p (Subgroup.inclusion hLP l) = l)
    (D : Subgroup L) (σ : Representation ℂ D V) (χ : P →* ℂˣ)
    (hχ : ∀ m : K.comap L.subtype, χ (Subgroup.inclusion hLP (m : L)) = 1) :
    let M := K.comap L.subtype
    let N := D.comap M.subtype
    let B := D.comap p
    let a := L.subtype.subgroupComap K
    let j := P.subtype.comp B.subtype
    let i := a.comp N.subtype
    let σB := scalarCharacterTwist (χ.comp B.subtype) (σ.comp (p.subgroupComap D))
    ∃ r : N →* B,
      (∀ n : N, K.subtype (i n) = j (r n)) ∧
      (∀ b : B, ∀ k : K, j b = K.subtype k → ∃ n : N, r n = b ∧ i n = k) ∧
      σB.comp r = σ.comp (M.subtype.subgroupComap D) := by
  intro M N B a j i σB
  let s : L →* P := Subgroup.inclusion hLP
  let r : N →* B := (s.comp (M.subtype.comp N.subtype)).codRestrict B (fun n ↦ by
    change p (s ((n : M) : L)) ∈ D
    rw [hp]
    exact n.property)
  refine ⟨r, fun _ ↦ rfl, ?_, ?_⟩
  · intro b k h
    change ((b : P) : G) = (k : G) at h
    let l : L := ⟨k, hPK ⟨h ▸ (b : P).property, k.property⟩⟩
    have hb : (b : P) = s l := Subtype.ext h
    have hl : l ∈ D := by
      have he : p (b : P) ∈ D := b.property
      rw [hb, hp] at he
      exact he
    let m : M := ⟨l, k.property⟩
    let n : N := ⟨m, hl⟩
    exact ⟨n, Subtype.ext hb.symm, Subtype.ext rfl⟩
  · ext n v
    have he : p.subgroupComap D (r n) = M.subtype.subgroupComap D n :=
      Subtype.ext (hp ((n : M) : L))
    change (χ (s ((n : M) : L)) : ℂ) • σ (p.subgroupComap D (r n)) v =
      σ (M.subtype.subgroupComap D n) v
    rw [hχ (n : M), Units.val_one, one_smul, he]

end Langlands.RealCoveringGroups
