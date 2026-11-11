import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineActionPolynomialCoefficients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddIntegralPolynomialIdentity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCoefficientIntertwiner

/-!
# Full complex reflection identities from the original integral intertwiners

For the same original compact carrier and spherical normalization, affine
dependence of every original Lie generator makes each original coefficient
a polynomial. The original intertwiners at every positive odd integer
give its reflection identity there, even if those representations are
reducible. The exact polynomial identity extends to every complex value.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The actual odd-integral spherical intertwiners and actual affine
generator formulas imply the reflection identity of every original
normalized coefficient for every complex parameter, including singular ones.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem spherical_coefficients_reflection_eq_of_affine_generators_and_integral_intertwiners
    {E H K g V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [ChartedSpace H K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ K V) (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (A B : g → Module.End ℂ V)
    (haffine : ∀ (z : ℂ) (X : g), σ z X = A X + z • B X)
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hdim : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0) (l : V →ₗ[ℂ] ℂ) (hl : l (v : V) = 1)
    (hKl : ∀ (k : K) (x : V), l (ρ k x) = l x)
    (T : ℕ → ρ.IntertwiningMap ρ) (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0)
    (hTv : ∀ n, T n (v : V) = c n • (v : V))
    (hT : ∀ (n : ℕ) (X : g) (x : V),
      T n (σ (2 * (n : ℂ) + 1) X x) = σ (-(2 * (n : ℂ) + 1)) X (T n x)) :
    ∀ z : ℂ,
      let q₁ := FreeAlgebra.lift ℂ
        (Sum.elim (jointActionCompactHom ρ (σ z)) (jointActionLieHom ρ (σ z)))
      let q₂ := FreeAlgebra.lift ℂ
        (Sum.elim (jointActionCompactHom ρ (σ (-z))) (jointActionLieHom ρ (σ (-z))))
      ∀ r : FreeAlgebra ℂ (K ⊕ g), l (q₁ r • (v : V)) = l (q₂ r • (v : V)) := by
  dsimp only
  intro z r
  let operators := fun z : ℂ ↦ Sum.elim (fun k : K ↦ ρ k) (fun X : g ↦ σ z X)
  let A₀ := Sum.elim (fun k : K ↦ ρ k) A
  let B₀ := Sum.elim (fun _ : K ↦ (0 : Module.End ℂ V)) B
  have hgen (z : ℂ) (i : K ⊕ g) : operators z i = A₀ i + z • B₀ i := by
    cases i with
    | inl k => simp only [operators, A₀, B₀, Sum.elim_inl, smul_zero, add_zero]
    | inr X => exact haffine z X
  have hgenNeg (z : ℂ) (i : K ⊕ g) : operators (-z) i = A₀ i + z • (-B₀ i) := by
    rw [hgen, neg_smul, smul_neg]
  let f := fun z : ℂ ↦ l (FreeAlgebra.lift ℂ (operators z) r (v : V))
  let g := fun z : ℂ ↦ l (FreeAlgebra.lift ℂ (operators (-z)) r (v : V))
  have hf : ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z :=
    exists_polynomial_cyclic_coefficient_of_affine_generators operators A₀ B₀ hgen r (v : V) l
  have hg : ∃ p : Polynomial ℂ, ∀ z, g z = p.eval z :=
    exists_polynomial_cyclic_coefficient_of_affine_generators
      (fun z ↦ operators (-z)) A₀ (fun i ↦ -B₀ i) hgenNeg r (v : V) l
  have hodd (n : ℕ) : f (2 * (n : ℂ) + 1) = g (2 * (n : ℂ) + 1) := by
    have h := spherical_coefficients_eq_of_nonzero_spherical_intertwiner
      ρ (σ (2 * (n : ℂ) + 1)) ρ (σ (-(2 * (n : ℂ) + 1)))
      hρ hdim v v hv l l hl hl hKl hKl (T n) (hT n) (c n) (hc n) (hTv n) r
    rw [freeAlgebra_original_jointAction_apply, freeAlgebra_original_jointAction_apply] at h
    exact h
  have hfg : f = g := eq_of_polynomial_dependence_and_positive_odd_eq f g hf hg hodd
  rw [freeAlgebra_original_jointAction_apply, freeAlgebra_original_jointAction_apply]
  exact congrFun hfg z

end Langlands.RealCoveringGroups
