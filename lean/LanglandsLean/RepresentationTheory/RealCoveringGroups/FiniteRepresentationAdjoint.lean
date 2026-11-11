import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LieGroups.HomomorphismLieAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Adjoint conjugacy and actual representation differentials

Home node: `unitary_shimura.adjoint_differential_spectra`.
The real differential is the existing orbit differential. Its complexification
and the adjoint action are the existing scalar extensions; no replacement
infinitesimal representation is introduced.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Differentiating conjugation intertwines the actual orbit differential
with the original group action.

Blueprint: unitary_shimura.adjoint_differential_spectra
-/
theorem finiteRepresentationDifferential_lieAdjoint
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (g : K) (X : GroupLieAlgebra I K) (v : V) :
    finiteRepresentationDifferential hV ρ hρ (LieGroups.lieAdjoint (I := I) g X)
      (ρ g v) = ρ g (finiteRepresentationDifferential hV ρ hρ X v) := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  let F := Fin (Module.finrank ℂ V) → ℂ
  let c : K → K := MulAut.conj g
  let T : F →L[ℝ] F := ((e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap).restrictScalars
    ℝ |>.toContinuousLinearMap
  have hT (w : V) : T (e w) = e (ρ g w) := by
    change e (ρ g (e.symm (e w))) = e (ρ g w)
    rw [e.symm_apply_apply]
  have hact : (fun x : K ↦ e (ρ x (ρ g v))) ∘ c =
      T ∘ (fun x : K ↦ e (ρ x v)) := by
    funext x
    change e (ρ (c x) (ρ g v)) = T (e (ρ x v))
    rw [hT]
    simp [c, MulAut.conj_apply, map_mul, Module.End.mul_apply, mul_assoc]
  have hs := (isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ
  have hc : ContMDiff I I ∞ c := LieGroups.contMDiff_conjugation g
  have hc1 : c 1 = 1 := by simp [c]
  have hleft := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := 𝓘(ℝ, F))
    (x := (1 : K)) (f := c) (g := fun x : K ↦ e (ρ x (ρ g v)))
    ((hs (ρ g v)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) hc1 X
  have hright := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, F))
    (f := fun x : K ↦ e (ρ x v)) (g := T) (1 : K)
    T.hasFDerivAt.hasMFDerivAt.mdifferentiableAt ((hs v).mdifferentiableAt (by simp)) X
  rw [T.hasFDerivAt.hasMFDerivAt.mfderiv] at hright
  apply e.injective
  simp only [finiteRepresentationDifferential_apply]
  rw [← hT]
  rw [finiteOrbitDerivative_map hV ρ e hρ, finiteOrbitDerivative_map hV ρ e hρ]
  change mfderiv I 𝓘(ℝ, F) (fun x : K ↦ e (ρ x (ρ g v))) 1
    (mfderiv I I c 1 X) =
      T (mfderiv I 𝓘(ℝ, F) (fun x : K ↦ e (ρ x v)) 1 X)
  rw [← hleft, hact]
  exact hright

/-- The actual complexified differential intertwines the complexified
adjoint action with the original representation.

Blueprint: unitary_shimura.adjoint_differential_spectra
-/
theorem complexifiedFiniteRepresentationDifferential_lieAdjoint
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (g : K) (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) (v : V) :
    complexifiedFiniteRepresentationDifferential hV ρ hρ
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g) z) (ρ g v) =
        ρ g (complexifiedFiniteRepresentationDifferential hV ρ hρ z v) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    simp only [complexificationLieEquiv_tmul, complexifiedFiniteRepresentationDifferential_tmul,
      LinearMap.smul_apply, map_smul, LieGroups.lieAdjointEquiv_apply]
    rw [finiteRepresentationDifferential_lieAdjoint]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

/-- Adjoint-conjugate complex Lie algebra elements have exactly the same
eigenvalues in the actual differentiated representation.

Blueprint: unitary_shimura.adjoint_differential_spectra
-/
theorem hasEigenvalue_complexifiedFiniteRepresentationDifferential_lieAdjoint_iff
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (g : K) (z : ℂ ⊗[ℝ] GroupLieAlgebra I K) (a : ℂ) :
    (complexifiedFiniteRepresentationDifferential hV ρ hρ
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g) z)).HasEigenvalue a ↔
        (complexifiedFiniteRepresentationDifferential hV ρ hρ z).HasEigenvalue a := by
  have hcancel (g : K) (v : V) : ρ g⁻¹ (ρ g v) = v := by
    change (ρ g⁻¹ * ρ g) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hinj (g : K) : Function.Injective (ρ g) := by
    intro v w h
    simpa only [hcancel] using congrArg (ρ g⁻¹) h
  have hcancel' (v : V) : ρ g (ρ g⁻¹ v) = v := by
    simpa only [inv_inv] using hcancel g⁻¹ v
  constructor
  · intro ha
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ρ g⁻¹ v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply hinj g
      rw [← complexifiedFiniteRepresentationDifferential_lieAdjoint,
        hcancel', hv.apply_eq_smul, map_smul, hcancel']
    · intro he
      apply hv.2
      have := congrArg (ρ g) he
      simpa only [hcancel', map_zero] using this
  · intro ha
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ρ g v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [complexifiedFiniteRepresentationDifferential_lieAdjoint,
        hv.apply_eq_smul, map_smul]
    · exact fun he ↦ hv.2 ((hinj g) (he.trans (map_zero (ρ g)).symm))

/-- Two-sided adjoint comparison up to sign identifies the actual spectral
level with the absolute eigenvalue bounds on the prescribed complex directions.

Blueprint: unitary_shimura.adjoint_differential_spectra
-/
theorem hasRepresentationLevelAtMost_iff_of_adjoint_comparisons
    {ι : Type*} (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (Z : ι → GroupLieAlgebra I K) (D : Set (ℂ ⊗[ℝ] GroupLieAlgebra I K))
    (hforward : ∀ j, ∃ x ∈ D, ∃ g : K,
      x = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (Complex.I ⊗ₜ[ℝ] Z j) ∨
      x = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (Complex.I ⊗ₜ[ℝ] Z j))
    (hconverse : ∀ x ∈ D, ∃ j, ∃ g : K,
      x = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (Complex.I ⊗ₜ[ℝ] Z j) ∨
      x = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g)
        (Complex.I ⊗ₜ[ℝ] Z j))
    (c : ℝ) :
    HasRepresentationLevelAtMost hV ρ hρ Z c ↔
      0 ≤ c ∧ ∀ x ∈ D, ∀ a : ℂ,
        (complexifiedFiniteRepresentationDifferential hV ρ hρ x).HasEigenvalue a →
          ‖a‖ ≤ c := by
  let d := complexifiedFiniteRepresentationDifferential hV ρ hρ
  let B (x : ℂ ⊗[ℝ] GroupLieAlgebra I K) := ∀ a : ℂ, (d x).HasEigenvalue a → ‖a‖ ≤ c
  have hneg (x) : B (-x) ↔ B x := by
    constructor
    · intro h a ha
      have he : (d (-x)).HasEigenvalue (-a) := by
        simpa only [map_neg, Module.End.hasEigenvalue_neg_iff, neg_neg] using ha
      simpa only [norm_neg] using h (-a) he
    · intro h a ha
      have he : (d x).HasEigenvalue (-a) := by
        simpa only [map_neg, Module.End.hasEigenvalue_neg_iff] using ha
      simpa only [norm_neg] using h (-a) he
  have hadj (g : K) (x) :
      B (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g) x) ↔ B x := by
    constructor
    · intro h a ha
      exact h a ((hasEigenvalue_complexifiedFiniteRepresentationDifferential_lieAdjoint_iff
        hV ρ hρ g x a).mpr ha)
    · intro h a ha
      exact h a ((hasEigenvalue_complexifiedFiniteRepresentationDifferential_lieAdjoint_iff
        hV ρ hρ g x a).mp ha)
  have heq (x y) (g : K)
      (h : x = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g) y ∨
        x = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) g) y) :
      B x ↔ B y := by
    rcases h with rfl | rfl
    · exact hadj g y
    · exact (hneg _).trans (hadj g y)
  change (0 ≤ c ∧ ∀ j, B (Complex.I ⊗ₜ[ℝ] Z j)) ↔ 0 ≤ c ∧ ∀ x ∈ D, B x
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x hx ↦ ?_⟩
    obtain ⟨j, g, hg⟩ := hconverse x hx
    exact (heq x _ g hg).mpr (h j)
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun j ↦ ?_⟩
    obtain ⟨x, hx, g, hg⟩ := hforward j
    exact (heq x _ g hg).mp (h x hx)

end Langlands.RealCoveringGroups
