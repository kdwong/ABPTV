import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages

/-!
# Induction in stages through a Levi projection
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- A subgroup containing the kernel of a retraction is the inverse image
of its intersection with the section.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem subgroup_comap_section_comap_eq_of_ker_le
    {P L : Type*} [Group P] [Group L] (p : P →* L) (s : L →* P)
    (hs : Function.RightInverse s p) (B : Subgroup P) (hB : p.ker ≤ B) :
    (B.comap s).comap p = B := by
  ext x
  change s (p x) ∈ B ↔ x ∈ B
  have hu : x * (s (p x))⁻¹ ∈ B := hB (by
    change p (x * (s (p x))⁻¹) = 1
    rw [map_mul, map_inv, hs, mul_inv_cancel])
  constructor
  · intro hx
    simpa only [inv_mul_cancel_right] using B.mul_mem hu hx
  · intro hx
    simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right, mul_assoc, inv_mul_cancel, mul_one]
      using B.mul_mem (B.inv_mem hu) hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The normalized induction of a Levi induced representation, inflated
by the Levi projection, is induction from the original inverse-image
subgroup. The comparison uses evaluation at the Levi identity.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_normalizedCoinduced_via_levi
    {P L G V : Type*} [Group P] [Group L] [Group G] [AddCommGroup V] [Module ℂ V]
    (p : P →* L) (hp : Function.Surjective p) (j : P →* G) (D : Subgroup L)
    (χ : P →* ℂˣ) (σ : Representation ℂ D V) :
    let B := D.comap p
    let σB := σ.comp (p.subgroupComap D)
    let ρ := scalarCharacterTwist χ ((coind D.subtype σ).comp p)
    let τ := scalarCharacterTwist (χ.comp B.subtype) σB
    ∃ e : Representation.Equiv (coind j ρ) (coind (j.comp B.subtype) τ),
      (∀ F g, (e F).val g = (F.val g).val 1) ∧
      ∀ F x g, (e F).val (j x * g) = (χ x : ℂ) • (F.val g).val (p x) := by
  intro B σB ρ τ
  obtain ⟨a, ha⟩ := exists_equiv_coinduced_of_surjective p hp D σ
  let ρ' := scalarCharacterTwist χ (coind B.subtype σB)
  let b : Representation.Equiv ρ ρ' := Representation.Equiv.mk a.toLinearEquiv (fun x ↦ by
    apply LinearMap.ext
    intro v
    change a ((χ x : ℂ) • ((coind D.subtype σ).comp p) x v) =
      (χ x : ℂ) • coind B.subtype σB x (a v)
    rw [map_smul]
    exact congrArg ((χ x : ℂ) • ·) (a.toIntertwiningMap.isIntertwining _ _ x v))
  let A := coindMap j b.toIntertwiningMap
  let B' := coindMap j b.symm.toIntertwiningMap
  let l : coindV j ρ ≃ₗ[ℂ] coindV j ρ' :=
    { A.toLinearMap with
      invFun := B'
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext g
        exact b.symm_apply_apply (f.val g)
      right_inv := fun f ↦ by
        apply Subtype.ext
        funext g
        exact b.apply_symm_apply (f.val g) }
  let e' : Representation.Equiv (coind j ρ) (coind j ρ') := Representation.Equiv.mk l A.isIntertwining'
  let e := e'.trans (coinducedTwistedTransitivity B.subtype j χ σB)
  have he (F : coindV j ρ) (g : G) : (e F).val g = (F.val g).val 1 := by
    change (a (F.val g)).val 1 = (F.val g).val 1
    rw [ha, map_one]
  refine ⟨e, he, fun F x g ↦ ?_⟩
  rw [he]
  have hF := congrArg (fun f : coindV D.subtype σ ↦ f.val 1) (F.property x g)
  change (F.val (j x * g)).val 1 = (χ x : ℂ) • (F.val g).val (1 * p x) at hF
  rwa [one_mul] at hF

set_option backward.isDefEq.respectTransparency false in
/-- Agreement of the compact values of an original inducing function
and of the inner Levi coefficient determines their parabolic values.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem coinduced_normalized_stages_eval_of_compact_agreement
    {P L G V : Type*} [Group P] [Group L] [Group G] [AddCommGroup V] [Module ℂ V]
    (p : P →* L) (hp : Function.Surjective p) (j : P →* G) (D K : Subgroup L)
    (χ : P →* ℂˣ) (σ : Representation ℂ D V) (s : K →* P)
    (hs : ∀ k : K, p (s k) = (k : L)) (hχ : ∀ k : K, χ (s k) = 1)
    (hDK : ∀ l : L, ∃ d : D, ∃ k : K, (d : L) * (k : L) = l)
    (f : coindV (j.comp (D.comap p).subtype)
      (scalarCharacterTwist (χ.comp (D.comap p).subtype) (σ.comp (p.subgroupComap D))))
    (w : coindV D.subtype σ) (hmatch : ∀ k : K, f.val (j (s k)) = w.val k) :
    ∀ y, f.val (j y) = (χ y : ℂ) • w.val (p y) := by
  obtain ⟨e, _, he⟩ := exists_equiv_normalizedCoinduced_via_levi p hp j D χ σ
  let F := e.symm f
  have hF : e F = f := e.apply_symm_apply f
  have hK (k : K) : (F.val 1).val k = w.val k := by
    have h := he F (s k) 1
    rw [hF, mul_one, hχ, Units.val_one, one_smul, hs] at h
    exact h.symm.trans (hmatch k)
  have hL (l : L) : (F.val 1).val l = w.val l := by
    obtain ⟨d, k, rfl⟩ := hDK l
    change (F.val 1).val (D.subtype d * (k : L)) = w.val (D.subtype d * (k : L))
    rw [(F.val 1).property, w.property, hK]
  intro y
  have hy := he F y 1
  rwa [hF, mul_one, hL] at hy

end Langlands.RealCoveringGroups
