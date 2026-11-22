import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalFPPFromLongForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanRankOne

/-! # Spherical FPP for the original split linear principal series

The original split Cartan and its compact adjoint action are prescribed.
All Cartan embeddings, Hermitian coordinates, Weyl matrices, longest and
Levi elements are constructed by the preceding theorems. The hypotheses
numbered 13 are the expressly admitted original standard-intertwiner
results. There is no FPP or matrix-realization hypothesis.

Every comparison of original rank-one operators is made at a
nonnegative real argument. Every reduced-word factor is proved to
belong to this ordinary domain. This belongs to task 11 of the fixed inventory.

## Conversion glossary

`Multiplicative A` denotes the additive split Cartan space `A` regarded as a
multiplicative group, so that its logarithm is a group homomorphism from the
original parabolic subgroup. It does not change the Cartan space or its
parameter functionals. Complex tensor products are complexifications of the
original real Lie algebra or Cartan representation.
-/

noncomputable section

open LieAlgebra LieModule Module RootPairing TauCeti Matrix Representation
open scoped Manifold ContDiff TensorProduct ComplexOrder Classical

namespace Langlands.RealCoveringGroups

local notation "CM[" S "," K "," μ "]" =>
  CompactMultiplicity S K (Representation.trivial ℂ ↥(S ⊓ K) ℂ) μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Spherical FPP for the original normalized series of a split real
linear group, relative to the admitted Section 13 results. The geometric
hypotheses are the original split Cartan, its adjoint compact action,
centralization by M, and normalized compact root triples. They impose
no restriction on the Dynkin type or root lengths.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem sphericalFPP_split_linear
    {G F L A₀ : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [AddCommGroup A₀] [Module ℝ A₀]
    (B K S : Subgroup G) (a : LieSubalgebra ℝ L)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (m : B →* ↥(S ⊓ K)) (logA : B →* Multiplicative A₀)
    (roots : Finset (A₀ →ₗ[ℝ] ℝ)) (cA : a →ₗ[ℝ] A₀)
    (b : (IsKilling.rootSystem a).Base)
    (μ : Representation ℂ K (ℂ ⊗[ℝ] L))
    (hbracket : ∀ k x y, μ k ⁅x,y⁆ = ⁅μ k x, μ k y⁆)
    (hfix : ∀ m : ↥(S ⊓ K), ∀ H : complexifiedLieSubalgebra a,
      μ (Subgroup.inclusion (inf_le_right : S ⊓ K ≤ K) m) (H : ℂ ⊗[ℝ] L) =
        (H : ℂ ⊗[ℝ] L))
    (c : InnerProductSpace.Core ℂ CM[S,K,μ]) :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let P := IsKilling.rootSystem a
    ∀ (E Fneg : h.root → ℂ ⊗[ℝ] L)
      (_ht : ∀ γ, IsSl2Triple ((IsKilling.coroot γ.1 : h) : ℂ ⊗[ℝ] L) (E γ) (Fneg γ))
      (_he : ∀ γ, E γ ∈ rootSpace h (γ.1 : h → ℂ))
      (_hf : ∀ γ, Fneg γ ∈ rootSpace h (-(γ.1 : h → ℂ)))
      (Q : h.root → ℂ → Module.End ℂ CM[S,K,μ])
      (QD : h.root → ℂ → Module.End ℂ (Dual ℂ (ℂ ⊗[ℝ] L)))
      (T : (Dual ℝ a) → Module.End ℂ CM[S,K,μ]),
      (∀ γ (z : ℝ), 0 ≤ z → ∀ f, (Q γ (z : ℂ) f).toLinearMap = QD γ (z : ℂ) f.toLinearMap) →
      (∀ γ (z : ℝ), 0 ≤ z →
        let D := LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((2⁻¹ : ℂ) • (E γ - Fneg γ))
        (∀ f, -D.dualMap f = 0 → QD γ (z : ℂ) f = f) ∧
        (∀ f, -D.dualMap f = Complex.I • f →
          QD γ (z : ℂ) f = ((1 - (z : ℂ)) / (1 + (z : ℂ))) • f) ∧
        (∀ f, -D.dualMap f = -Complex.I • f →
          QD γ (z : ℂ) f = ((1 - (z : ℂ)) / (1 + (z : ℂ))) • f)) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ q, (∀ β : b.support, 0 ≤ P.toLinearMap q (P.coroot β)) →
        w₀ • q = -q → ∀ x y, c.inner x (T q y) = star (c.inner y (T q x))) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ (f : a.root ≃ h.root),
        (∀ (α : a.root) (X : a) (Z : h),
          (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → (f α).1 Z = (α.1 X : ℂ)) →
        ∀ (uL lL : List b.support),
        wordProd P b uL * wordProd P b lL = w₀ →
        uL.length = (inversions P b (wordProd P b uL)).ncard →
        lL.length = (inversions P b (wordProd P b lL)).ncard →
        uL.length + lL.length = (inversions P b w₀).ncard →
        ∀ q, (∀ β : b.support, 0 ≤ P.toLinearMap q (P.coroot β)) →
        T q =
          ((reducedWeylFactors P b uL).map (fun v ↦
            Q (f v.1) ((P.toLinearMap q (P.coroot
              (P.weylGroupToPerm (wordProd P b lL)⁻¹ v.2)) : ℝ) : ℂ))).prod *
          ((reducedWeylFactors P b lL).map (fun v ↦
            Q (f v.1) ((P.toLinearMap q (P.coroot v.2) : ℝ) : ℂ))).prod) →
      (∀ (w₀ : P.weylGroup),
        (∀ β, b.IsPos β → ¬ b.IsPos (P.weylGroupToPerm w₀ β)) →
        ∀ ν : A₀ →ₗ[ℝ] ℂ, (∀ H, (ν H).im = 0) →
        (∀ β : b.support, 0 ≤ (ν (cA (P.coroot β))).re) →
        SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν →
        w₀ • (Complex.reLm.comp (ν.comp cA)) = -(Complex.reLm.comp (ν.comp cA)) ∧
          ∀ x, 0 ≤ c.inner x (T (Complex.reLm.comp (ν.comp cA)) x)) →
      SphericalFPP (F := F) B K m logA roots (b.support.image (cA ∘ P.coroot)) := by
  classical
  dsimp only
  let h := complexifiedLieSubalgebra a
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let P := IsKilling.rootSystem a
  intro E Fneg ht he hf Q QD T hrestrict h13_rankone h13_adjoint h13_12 h13_10
  obtain ⟨f, i, o, ρ, j, J, hfroot, _, hi, hiv, hJdef, hJ, hj, hρj, hmetric, hnorm⟩ :=
    exists_original_cartan_coordinates S K a μ hbracket hfix c
  obtain ⟨w₀, hw₀⟩ := exists_chamber_reversing_weyl_element P b
  have hQ (β : b.support) (z : ℝ) (hz : 0 ≤ z) (x) :
      Q (f β) (z : ℂ) (J x) = J (LinearMap.toMatrix'
        (normalizedWeylFactor (Matrix.toLin' (ρ (RootPairing.weylGroup.ofIdx P β))) (z : ℂ)) *ᵥ x) := by
    have hden : 1 + (z : ℂ) ≠ 0 := by
      have hr : (1 : ℝ) + z ≠ 0 := by linarith
      exact_mod_cast hr
    obtain ⟨hzero, hplus, hminus⟩ := h13_rankone (f β) z hz
    have hr := original_cartan_rank_one_of_section13 S K h (f β) μ i hiv
      (E (f β)) (Fneg (f β)) (ht (f β)) (he (f β)) (hf (f β))
      (QD (f β) (z : ℂ)) (Q (f β) (z : ℂ)) (hrestrict (f β) z hz)
      (z : ℂ) hden hzero hplus hminus (o x)
    calc
      Q (f β) (z : ℂ) (J x) = Q (f β) (z : ℂ) (i (o x)) := by rw [hJdef]; rfl
      _ = i (normalizedWeylFactor ((IsKilling.rootSystem h).coreflection (f β)).toLinearMap (z : ℂ) (o x)) := hr
      _ = J (LinearMap.toMatrix'
          (normalizedWeylFactor (Matrix.toLin' (ρ (RootPairing.weylGroup.ofIdx P β))) (z : ℂ)) *ᵥ x) :=
        (hnorm β (z : ℂ) x).symm
  intro ν hreal hdom hu H hH
  have hνdom (β : b.support) : 0 ≤ (ν (cA (P.coroot β))).re := by
    apply hdom
    exact Finset.mem_image.mpr ⟨β, β.property, rfl⟩
  obtain ⟨hopp, hpos⟩ := h13_10 w₀ hw₀ ν hreal hνdom hu
  by_contra hbound
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hH
  apply original_long_form_fpp_obstruction P b ρ j hj hρj J hJ c hmetric w₀ hw₀
    (fun β z ↦ Q (f β) z) hQ T (h13_adjoint w₀ hw₀) (h13_12 w₀ hw₀ f hfroot)
    (Complex.reLm.comp (ν.comp cA)) (fun β ↦ hνdom β) hopp ?_ hpos
  refine ⟨⟨β, hβ⟩, ?_⟩
  exact lt_of_not_ge hbound

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.sphericalFPP_split_linear
