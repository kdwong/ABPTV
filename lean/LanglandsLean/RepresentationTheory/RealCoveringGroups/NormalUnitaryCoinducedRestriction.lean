import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitaryCoinduction
import Mathlib.Tactic

/-!
# The actual normal-subgroup action in the original coinduced coordinates

Original coinduced covariance gives the literal conjugate inducing action
in each inverse-coset coordinate. The conjugations are automorphisms of
the same original normal subgroup, and their inducing actions remain
unitary. Topological irreducibility is transported through these actual
automorphisms, without any algebraic irreducibility assumption.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original normal-subgroup restriction of the actual coinduced
Hilbert representation acts diagonally by the original conjugate inducing
representations, in its literal inverse-coset coordinates.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normal_subgroup_unitary_coinduced_coordinate_action
    {G W : Type*} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (τ : ContRepresentation ℂ H W)
    (hτ : ∀ (h : H) (v w : W), inner ℂ (τ h v) (τ h w) = inner ℂ v w) :
    let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    let U := PiLp 2 (fun _ : G ⧸ H ↦ W)
    ∀ (σ : ContRepresentation ℂ G U)
      (e : Representation.Equiv (Representation.coind H.subtype τ.toRepresentation)
        σ.toRepresentation),
      (∀ (f : Representation.coindV H.subtype τ.toRepresentation) (q : G ⧸ H),
        e f q = f.val q.out⁻¹) →
      ∃ (d : G ⧸ H → MulAut H) (κ : G ⧸ H → ContRepresentation ℂ H W),
        (∀ (q : G ⧸ H) (h : H), (d q h : G) = q.out⁻¹ * (h : G) * q.out) ∧
        (∀ (q : G ⧸ H) (h : H), κ q h = τ (d q h)) ∧
        (∀ (q : G ⧸ H) (h : H) (v w : W),
          inner ℂ (κ q h v) (κ q h w) = inner ℂ v w) ∧
        ∀ (h : H) (u : U) (q : G ⧸ H), (σ (h : G) u) q = κ q h (u q) := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  dsimp only
  intro σ e he
  let Q := G ⧸ H
  let U := PiLp 2 (fun _ : Q ↦ W)
  let ρ := Representation.coind H.subtype τ.toRepresentation
  let d : Q → MulAut H := fun q ↦ {
    toFun := fun h ↦ ⟨q.out⁻¹ * (h : G) * q.out, by
      simpa only [inv_inv] using
        (inferInstance : H.Normal).conj_mem (h : G) h.property q.out⁻¹⟩
    invFun := fun h ↦ ⟨q.out * (h : G) * q.out⁻¹,
      (inferInstance : H.Normal).conj_mem (h : G) h.property q.out⟩
    left_inv := fun h ↦ by apply Subtype.ext; simp only; group
    right_inv := fun h ↦ by apply Subtype.ext; simp only; group
    map_mul' := fun h k ↦ by apply Subtype.ext; simp only; group }
  let κ : Q → ContRepresentation ℂ H W := fun q ↦
    ⟨τ.toMonoidHom.comp (d q).toMonoidHom⟩
  have hd (q : Q) (h : H) : (d q h : G) = q.out⁻¹ * (h : G) * q.out := rfl
  refine ⟨d, κ, hd, (fun _ _ ↦ rfl), ?_, ?_⟩
  · intro q h v w
    exact hτ (d q h) v w
  · intro h u q
    obtain ⟨f, rfl⟩ := e.surjective u
    have hE := congrArg (fun v : U ↦ v q)
      (e.toIntertwiningMap.isIntertwining ρ σ.toRepresentation (h : G) f)
    rw [he] at hE
    have hcov := f.property (d q h) q.out⁻¹
    have hprod : (d q h : G) * q.out⁻¹ = q.out⁻¹ * (h : G) := by
      rw [hd]
      group
    rw [hprod] at hcov
    change (σ (h : G) (e f)) q = τ (d q h) ((e f) q)
    rw [← hE, he]
    exact hcov

set_option backward.isDefEq.respectTransparency false in
/-- Literal topological irreducibility is preserved by composing the
original subgroup representation with an actual group automorphism.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem topological_irreducible_contRepresentation_comp_mulAut
    {H W : Type*} [Group H] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (τ : ContRepresentation ℂ H W)
    (hirr : ∀ S : Submodule ℂ W, IsClosed (S : Set W) →
      (∀ (h : H) (w : W), w ∈ S → τ h w ∈ S) → S = ⊥ ∨ S = ⊤)
    (d : MulAut H) :
    ∀ S : Submodule ℂ W, IsClosed (S : Set W) →
      (∀ (h : H) (w : W), w ∈ S → τ (d h) w ∈ S) → S = ⊥ ∨ S = ⊤ := by
  intro S hclosed hstable
  apply hirr S hclosed
  intro h w hw
  obtain ⟨h₀, rfl⟩ := d.surjective h
  exact hstable h₀ w hw

end Langlands.RealCoveringGroups
