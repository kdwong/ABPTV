import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan

/-!
# Compact Cartans from spanning strongly orthogonal roots

Home node: `unitary_shimura.spanning_strongly_orthogonal_roots`.
-/

noncomputable section
open LieAlgebra LieModule
namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A strongly orthogonal family with zero common root kernel has a compact-generator
span equal to its full centralizer.

Blueprint: unitary_shimura.spanning_strongly_orthogonal_roots
-/
theorem selfCentralizing_compact_root_span_of_commonRootKernel_eq_bot
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j ∈ S, φ j ≠ 0)
    (he : ∀ j ∈ S, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j ∈ S, ∀ X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (hker : (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥) :
    ∀ X : L, (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), X⁆ = 0) →
      X ∈ Submodule.span ℝ
        ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)) := by
  classical
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨c, b, hb, hsum, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a ϑ ha S hS φ hφ he hτ
  let : b.IsCartanSubalgebra := hb
  have hbT : b.toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [hker, Submodule.map_bot, bot_sup_eq] at hsum
    exact hsum
  intro X hX
  have hkerX : Submodule.span ℝ (Z '' (↑S : Set a.root)) ≤
      (LieAlgebra.ad ℝ L X).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change ⁅X, Z j⁆ = 0
    rw [← lie_skew, hX j hj, neg_zero]
  have hnorm : X ∈ b.normalizer := by
    apply (b.mem_normalizer_iff X).mpr
    intro y hy
    have hyT : y ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hy
    have hxy : ⁅X, y⁆ = 0 := hkerX hyT
    rw [hxy]
    exact b.zero_mem
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hnorm
  exact hbT ▸ hnorm

end Langlands.RealCoveringGroups
