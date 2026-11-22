import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalSphericalFPP
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.AmbientLongForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanMultiplicity

/-! # The FPP deduction for the original normalized spherical series

The unitarity predicate is the existing predicate for the original
normalized principal series. The long operators act on the existing
CompactMultiplicity. The Section 13 results are explicit hypotheses.
The Cartan reflection realization must still be supplied by the original
split-group geometry; this theorem does not assert that existence.
This is a constituent of task 11 in the fixed proof inventory.

## Conversion glossary

`Multiplicative A` denotes the additive split Cartan space `A` regarded as a
multiplicative group, so that its logarithm is a group homomorphism from the
original parabolic subgroup. It does not change the Cartan space or its
parameter functionals. Complex tensor products are complexifications of the
original real Lie algebra or Cartan representation.
-/

noncomputable section

open RootPairing TauCeti Matrix Module
open scoped Manifold ContDiff ComplexOrder Classical

namespace Langlands.RealCoveringGroups

variable {G F A U ι n : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
  [AddCommGroup A] [Module ℝ A] [AddCommGroup U] [Module ℂ U]
  [Fintype ι] [Fintype n] [DecidableEq n]

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

local notation "CM[" S "," K "," μ "]" =>
  CompactMultiplicity S K (Representation.trivial ℂ ↥(S ⊓ K) ℂ) μ

/-- The original spherical FPP follows from the original compact
multiplicity form, the proved Cartan comparison, and the admitted
Section 13 identities. No FPP hypothesis is assumed. The additional
Cartan-realization arguments are displayed explicitly. -/
theorem sphericalFPP_of_original_cartan_comparison
    (B K S : Subgroup G) (m : B →* ↥(S ⊓ K)) (logA : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (simpleCoroots : Finset A)
    (P : RootPairing ι ℝ (Dual ℝ A) A)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
    (hpair : ∀ q H, P.toLinearMap q H = q H) (b : P.Base)
    (hsimple : simpleCoroots = b.support.image P.coroot)
    (μ : Representation ℂ K U)
    (ρ : P.weylGroup →* Matrix n n ℂ)
    (j : (Dual ℝ A) →ₗ[ℝ] (n → ℂ)) (hj : Function.Injective j)
    (hρj : ∀ w q, ρ w *ᵥ j q = j (w • q))
    (J : (n → ℂ) →ₗ[ℂ] CM[S,K,μ]) (hJ : Function.Injective J)
    (c : InnerProductSpace.Core ℂ CM[S,K,μ])
    (hmetric : ∀ x y, c.inner (J x) (J y) = star x ⬝ᵥ y)
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (Q : b.support → ℂ → Module.End ℂ CM[S,K,μ])
    (hQ : ∀ i (z : ℝ), 0 ≤ z → ∀ x, Q i (z : ℂ) (J x) =
      J (R[ρ (RootPairing.weylGroup.ofIdx P i),(z : ℂ)] *ᵥ x))
    (T : (Dual ℝ A) → Module.End ℂ CM[S,K,μ])
    (h13_adjoint : ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      w₀ • q = -q → ∀ x y, c.inner x (T q y) = star (c.inner y (T q x)))
    (h13_12 : ∀ (uL lL : List b.support),
      wordProd P b uL * wordProd P b lL = w₀ →
      uL.length = (inversions P b (wordProd P b uL)).ncard →
      lL.length = (inversions P b (wordProd P b lL)).ncard →
      uL.length + lL.length = (inversions P b w₀).ncard →
      ∀ q, (∀ i : b.support, 0 ≤ P.toLinearMap q (P.coroot i)) →
      T q =
        ((reducedWeylFactors P b uL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot
            (P.weylGroupToPerm (wordProd P b lL)⁻¹ f.2)) : ℝ) : ℂ))).prod *
        ((reducedWeylFactors P b lL).map (fun f ↦
          Q f.1 ((P.toLinearMap q (P.coroot f.2) : ℝ) : ℂ))).prod)
    (h13_10 : ∀ ν : A →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) →
      (∀ i : b.support, 0 ≤ (ν (P.coroot i)).re) →
      SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν →
      w₀ • (Complex.reLm.comp ν) = -(Complex.reLm.comp ν) ∧
        ∀ x, 0 ≤ c.inner x (T (Complex.reLm.comp ν) x)) :
    SphericalFPP (F := F) B K m logA roots simpleCoroots := by
  classical
  intro ν hreal hdom hu H hH
  have hνdom (i : b.support) : 0 ≤ (ν (P.coroot i)).re := by
    apply hdom
    rw [hsimple]
    exact Finset.mem_image.mpr ⟨i, i.property, rfl⟩
  obtain ⟨hopp, hpos⟩ := h13_10 ν hreal hνdom hu
  by_contra hbound
  have hmem : H ∈ b.support.image P.coroot := hsimple ▸ hH
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
  apply original_long_form_fpp_obstruction P b ρ j hj hρj J hJ c hmetric w₀ hw₀ Q hQ T
    h13_adjoint h13_12 (Complex.reLm.comp ν)
    (fun k ↦ by rw [hpair]; exact hνdom k) hopp ?_ hpos
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [hpair]
  exact lt_of_not_ge hbound

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.sphericalFPP_of_original_cartan_comparison
