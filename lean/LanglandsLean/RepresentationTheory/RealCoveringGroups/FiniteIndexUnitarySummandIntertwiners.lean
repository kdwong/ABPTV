import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitaryCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteOperatorAlgebraEigenvalue
import Mathlib.Tactic

/-!
# The actual continuous maps supplied by a finite-index unitary summand

The original bounded subgroup-equivariant projection and inclusion give
the original equivariant function and finite sum of translated vectors.
The existing unitary coinduced realization makes both maps bounded.
Their full group equivariance is derived from the original covariance
and the actual coset permutation. Their composition has identity diagonal
blocks on the original inducing Hilbert space. No finite commutant or
closed-range conclusion is assumed here.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- A genuine bounded subgroup summand gives actual continuous maps in
both directions between the original representation and its original
unitary coinduced Hilbert realization, with identity diagonal blocks.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finiteIndex_unitary_summand_intertwiners
    {G V W : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (H : Subgroup G) [H.FiniteIndex]
    (π : ContRepresentation ℂ G V) (τ : ContRepresentation ℂ H W)
    (hτ : ∀ (h : H) (v w : W), inner ℂ (τ h v) (τ h w) = inner ℂ v w)
    (P : V →L[ℂ] W) (J : W →L[ℂ] V)
    (hP : ∀ (h : H) (v : V), P (π h v) = τ h (P v))
    (hJ : ∀ (h : H) (w : W), J (τ h w) = π h (J w))
    (hPJ : ∀ w : W, P (J w) = w) :
    let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    let U := PiLp 2 (fun _ : G ⧸ H ↦ W)
    let c := PiLp.continuousLinearEquiv 2 ℂ (fun _ : G ⧸ H ↦ W)
    ∃ (σ : ContRepresentation ℂ G U)
      (e : Representation.Equiv (Representation.coind H.subtype τ.toRepresentation)
        σ.toRepresentation) (F : V →L[ℂ] U) (L : U →L[ℂ] V),
      (∀ (f : Representation.coindV H.subtype τ.toRepresentation) (q : G ⧸ H),
        e f q = f.val q.out⁻¹) ∧
      (∀ (g : G) (u z : U), inner ℂ (σ g u) (σ g z) = inner ℂ u z) ∧
      (∀ (v : V) (q : G ⧸ H), F v q = P (π q.out⁻¹ v)) ∧
      (∀ u : U, L u = ∑ q : G ⧸ H, π q.out (J (u q))) ∧
      (∀ (g : G) (v : V), F (π g v) = σ g (F v)) ∧
      (∀ (g : G) (u : U), L (σ g u) = π g (L u)) ∧
      ∀ (q : G ⧸ H) (w : W), F (L (c.symm (Pi.single q w))) q = w := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  dsimp only
  let Q := G ⧸ H
  let U := PiLp 2 (fun _ : Q ↦ W)
  let C := Representation.coindV H.subtype τ.toRepresentation
  let ρ := Representation.coind H.subtype τ.toRepresentation
  obtain ⟨σ, e, he, hσ⟩ := exists_finiteIndex_unitary_coinduced_realization H τ hτ
  let c := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Q ↦ W)
  let F : V →L[ℂ] U := c.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun q : Q ↦ P.comp (π q.out⁻¹))
  let ev : Q → U →L[ℂ] W := fun q ↦
    (ContinuousLinearMap.proj q).comp c.toContinuousLinearMap
  let L : U →L[ℂ] V := ∑ q : Q, (π q.out).comp (J.comp (ev q))
  have hFpoint (v : V) (q : Q) : F v q = P (π q.out⁻¹ v) := rfl
  have hLpoint (u : U) : L u = ∑ q : Q, π q.out (J (u q)) := by
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ev, ContinuousLinearMap.proj_apply]
    rfl
  let F₀ : V →ₗ[ℂ] C := {
    toFun := fun v ↦ ⟨fun g ↦ P (π g v), by
      intro h g
      change P (π.toRepresentation ((h : G) * g) v) = τ h (P (π g v))
      rw [map_mul, Module.End.mul_apply]
      exact hP h (π g v)⟩
    map_add' := fun v w ↦ by
      apply Subtype.ext
      funext g
      simp only [map_add, Pi.add_apply]
    map_smul' := fun z v ↦ by
      apply Subtype.ext
      funext g
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hFactual (v : V) : F v = e (F₀ v) := by
    ext q
    rw [hFpoint, he]
    rfl
  have hFgroup (g : G) (v : V) : F (π g v) = σ g (F v) := by
    calc
      F (π g v) = e (F₀ (π g v)) := hFactual _
      _ = e (ρ g (F₀ v)) := by
        congr 1
        apply Subtype.ext
        funext x
        change P (π.toRepresentation x (π.toRepresentation g v)) =
          P (π.toRepresentation (x * g) v)
        rw [map_mul, Module.End.mul_apply]
      _ = σ g (e (F₀ v)) :=
        e.toIntertwiningMap.isIntertwining ρ σ.toRepresentation g (F₀ v)
      _ = σ g (F v) := by rw [← hFactual]
  have hLgroup (g : G) (u : U) : L (σ g u) = π g (L u) := by
    obtain ⟨f, rfl⟩ := e.surjective u
    let p : Q ≃ Q := MulAction.toPerm (g⁻¹ : G)
    have hσvalue (q : Q) : (σ g (e f)) q = f.val (q.out⁻¹ * g) := by
      have h := congrArg (fun v : U ↦ v q)
        (e.toIntertwiningMap.isIntertwining ρ σ.toRepresentation g f)
      rw [he] at h
      exact h.symm
    have hterm (q : Q) : π q.out (J ((σ g (e f)) q)) =
        π g (π (p q).out (J ((e f) (p q)))) := by
      have hmk : (QuotientGroup.mk (g⁻¹ * q.out) : Q) = p q := by
        change g⁻¹ • (QuotientGroup.mk q.out : Q) = g⁻¹ • q
        rw [Quotient.out_eq]
      have hrel : QuotientGroup.leftRel H (g⁻¹ * q.out) (p q).out :=
        Quotient.exact (hmk.trans (Quotient.out_eq (p q)).symm)
      have hmem : q.out⁻¹ * g * (p q).out ∈ H := by
        have h := QuotientGroup.leftRel_apply.mp hrel
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using h
      let h : H := ⟨q.out⁻¹ * g * (p q).out, hmem⟩
      have hvalue : f.val (q.out⁻¹ * g) = τ h (f.val (p q).out⁻¹) := by
        have hf := f.property h (p q).out⁻¹
        simpa only [h, mul_assoc, mul_inv_cancel, mul_one] using hf.symm
      rw [hσvalue, hvalue, hJ, he]
      have hprod : q.out * (h : G) = g * (p q).out := by
        dsimp only [h]
        group
      change π.toRepresentation q.out
        (π.toRepresentation (h : G) (J (f.val (p q).out⁻¹))) =
          π.toRepresentation g (π.toRepresentation (p q).out (J (f.val (p q).out⁻¹)))
      rw [← Module.End.mul_apply, ← map_mul, hprod, map_mul, Module.End.mul_apply]
    rw [hLpoint, hLpoint, map_sum]
    exact (Finset.sum_congr rfl fun q _ ↦ hterm q).trans
      (Equiv.sum_comp p (fun q : Q ↦ π g (π q.out (J ((e f) q)))))
  have hLsingle (q : Q) (w : W) : L (c.symm (Pi.single q w)) = π q.out (J w) := by
    rw [hLpoint]
    have hsingle (p : Q) : (c.symm (Pi.single q w)) p = Pi.single q w p := rfl
    simp only [hsingle]
    rw [Finset.sum_eq_single q]
    · simp only [Pi.single_eq_same]
    · intro p _ hp
      simp only [Pi.single_eq_of_ne hp, map_zero]
    · intro hq
      exact (hq (Finset.mem_univ q)).elim
  refine ⟨σ, e, F, L, he, hσ, hFpoint, hLpoint, hFgroup, hLgroup, ?_⟩
  intro q w
  rw [hFpoint, hLsingle]
  change P (π.toRepresentation q.out⁻¹ (π.toRepresentation q.out (J w))) = w
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hPJ]

end Langlands.RealCoveringGroups
