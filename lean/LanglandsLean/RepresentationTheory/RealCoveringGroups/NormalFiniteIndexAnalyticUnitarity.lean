import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitarySummandIntertwiners
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalUnitaryCoinducedRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitaryCommutantMultiplicationTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteContinuousOperatorEigenvalue
import Mathlib.Tactic

/-!
# The original normal finite-index unitary summand implication

The original bounded summand constructs actual equivariant maps into and
out of the original unitary coinduced Hilbert realization. Normality
derives the actual diagonal conjugate restriction. Continuous Schur
constructs its finite bounded commutant, and the actual identity diagonal
blocks derive its nonzero multiplication trace. The resulting actual
eigenvalue gives closed range and the invariant form with bounds in the
original norm. None of these intermediate conclusions is assumed.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- An actual topologically irreducible unitary bounded summand of the
original restriction to a normal finite-index subgroup gives an invariant
Hermitian form equivalent to the prescribed whole-group norm.
No algebraic irreducibility or preconstructed finite commutant is assumed.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_invariant_hermitianForm_of_normal_finiteIndex_unitary_summand
    {G V W : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [Nontrivial W]
    (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (π : ContRepresentation ℂ G V) (τ : ContRepresentation ℂ H W)
    (hτ : ∀ (h : H) (v w : W), inner ℂ (τ h v) (τ h w) = inner ℂ v w)
    (hirrπ : ∀ S : Submodule ℂ V, IsClosed (S : Set V) →
      (∀ (g : G) (v : V), v ∈ S → π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hirrτ : ∀ S : Submodule ℂ W, IsClosed (S : Set W) →
      (∀ (h : H) (v : W), v ∈ S → τ h v ∈ S) → S = ⊥ ∨ S = ⊤)
    (P : V →L[ℂ] W) (J : W →L[ℂ] V)
    (hP : ∀ (h : H) (v : V), P (π h v) = τ h (P v))
    (hJ : ∀ (h : H) (w : W), J (τ h w) = π h (J w))
    (hPJ : ∀ w : W, P (J w) = w) :
    ∃ (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (a C : ℝ),
      b.IsSymm ∧
      (∀ (g : G) (v w : V), b (π g v) (π g w) = b v w) ∧
      0 < a ∧ 0 < C ∧
      (∀ v : V, a * ‖v‖ ^ 2 ≤ (b v v).re) ∧
      ∀ v : V, (b v v).re ≤ C * ‖v‖ ^ 2 := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let Q := G ⧸ H
  let U := PiLp 2 (fun _ : Q ↦ W)
  let c := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Q ↦ W)
  obtain ⟨σ, e, F, L, he, hσ, hFpoint, hLpoint, hF, hL, hdiag⟩ :=
    exists_finiteIndex_unitary_summand_intertwiners H π τ hτ P J hP hJ hPJ
  obtain ⟨d, κ, hd, hκpoint, hκ, hσHpoint⟩ :=
    normal_subgroup_unitary_coinduced_coordinate_action H τ hτ σ e he
  have hirrκ (q : Q) : ∀ S : Submodule ℂ W, IsClosed (S : Set W) →
      (∀ (h : H) (w : W), w ∈ S → κ q h w ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hclosed hstable
    apply topological_irreducible_contRepresentation_comp_mulAut τ hirrτ (d q) S hclosed
    intro h w hw
    have hmem := hstable h w hw
    rw [hκpoint] at hmem
    exact hmem
  let σH := σ.restrict H.subtype
  let B := Subalgebra.centralizer ℂ (Set.range σH)
  have hAmem : F.comp L ∈ B := by
    apply Subalgebra.mem_centralizer_iff.mpr
    rintro _ ⟨h, rfl⟩
    apply ContinuousLinearMap.ext
    intro u
    change σ (h : G) (F (L u)) = F (L (σ (h : G) u))
    rw [hL, hF]
  let A : B := ⟨F.comp L, hAmem⟩
  obtain ⟨hfinite, htraceEq, htrace⟩ :=
    unitary_commutant_mul_trace_eq_finrank_of_identity_diagonal
      (fun _ : Q ↦ W) κ hκ hirrκ σH hσHpoint A hdiag
  letI : Module.Finite ℂ B := hfinite
  obtain ⟨λ, hλ, hEigen⟩ :=
    exists_nonzero_eigenvalue_of_finite_continuous_operator_trace B A htrace
  change Module.End.HasEigenvalue (F.comp L).toLinearMap λ at hEigen
  exact exists_invariant_hermitianForm_with_norm_bounds_of_composite_eigenvalue
    π σ hσ hirrπ F L hF hL λ hλ hEigen

end Langlands.RealCoveringGroups
