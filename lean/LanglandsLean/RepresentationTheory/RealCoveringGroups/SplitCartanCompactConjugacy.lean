import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanWeights

/-!
# Compact conjugacy of the original split Cartans

The original Cartan involution, faithful real Cartan realization and
actual adjoint action are retained. Regular centralizer identities and
the compact orbit theorem prove both dimension inequalities before
identifying the two original Cartans. No equality of ranks is assumed.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance splitCartanCompactRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {G E : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "IG" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra IG G

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Two original abelian anti-fixed subalgebras with regular centralizer
elements are conjugate by the original compact identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactIdentity_lieAdjoint_maps_splitCartan_of_regular
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff IG 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a b : LieSubalgebra ℝ L)
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (hb : ∀ X : b, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (hab : ∀ X Y : a, ⁅(X : L), (Y : L)⁆ = 0)
    (hbb : ∀ X Y : b, ⁅(X : L), (Y : L)⁆ = 0)
    (H : a) (J : b)
    (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (hJ : ∀ X : L, ⁅(J : L), X⁆ = 0 ↔ X ∈ b) :
    ∃ u : cartanFixedSubgroup θ,
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      a.map (LieGroups.lieAdjointEquiv (I := IG) (u : G)).toLieHom = b := by
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨u, hu, hAH⟩ := exists_compactIdentity_lieAdjoint_mem_of_splitCartan
    θ hs hi ρ hρ hρi hρθ b hb J hJ (H : L) (ha H)
  obtain ⟨v, _, hBJ⟩ := exists_compactIdentity_lieAdjoint_mem_of_splitCartan
    θ hs hi ρ hρ hρi hρθ a ha H hH (J : L) (hb J)
  let A := LieGroups.lieAdjointEquiv (I := IG) (u : G)
  let B := LieGroups.lieAdjointEquiv (I := IG) (v : G)
  have hfirst : b.toSubmodule ≤ a.toSubmodule.map A.toLinearMap := by
    intro X hX
    have hpre : A.symm X ∈ a := (hH _).mp (by
      apply A.injective
      change A ⁅(H : L), A.symm X⁆ = A 0
      rw [A.map_lie, A.apply_symm_apply, map_zero]
      exact hbb ⟨_, hAH⟩ ⟨_, hX⟩)
    exact ⟨A.symm X, hpre, A.apply_symm_apply X⟩
  have hsecond : a.toSubmodule ≤ b.toSubmodule.map B.toLinearMap := by
    intro X hX
    have hpre : B.symm X ∈ b := (hJ _).mp (by
      apply B.injective
      change B ⁅(J : L), B.symm X⁆ = B 0
      rw [B.map_lie, B.apply_symm_apply, map_zero]
      exact hab ⟨_, hBJ⟩ ⟨_, hX⟩)
    exact ⟨B.symm X, hpre, B.apply_symm_apply X⟩
  have hdim : Module.finrank ℝ a ≤ Module.finrank ℝ b := by
    calc
      Module.finrank ℝ a ≤ Module.finrank ℝ (b.toSubmodule.map B.toLinearMap) :=
        Submodule.finrank_mono hsecond
      _ = Module.finrank ℝ b := LinearEquiv.finrank_map_eq B.toLinearEquiv b.toSubmodule
  have heq : a.toSubmodule.map A.toLinearMap = b.toSubmodule := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le hfirst
    calc
      Module.finrank ℝ (a.toSubmodule.map A.toLinearMap) = Module.finrank ℝ a :=
        LinearEquiv.finrank_map_eq A.toLinearEquiv a.toSubmodule
      _ ≤ Module.finrank ℝ b := hdim
  refine ⟨u, hu, ?_⟩
  ext X
  exact show X ∈ a.toSubmodule.map A.toLinearMap ↔ X ∈ b.toSubmodule from
    heq ▸ Iff.rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The original compact identity component conjugates any two original
abelian split Cartan subalgebras negated by the same Cartan involution.
The regular elements are derived from the original reductive split
Cartan hypotheses.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_compactIdentity_lieAdjoint_maps_splitCartan
    [HasCentralRadical ℝ L]
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff IG 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a b : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] [IsTriangularizable ℝ b L]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (hb : ∀ X : b, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (hab : ∀ X Y : a, ⁅(X : L), (Y : L)⁆ = 0)
    (hbb : ∀ X Y : b, ⁅(X : L), (Y : L)⁆ = 0) :
    ∃ u : cartanFixedSubgroup θ,
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      a.map (LieGroups.lieAdjointEquiv (I := IG) (u : G)).toLieHom = b := by
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨H, hH⟩ := exists_element_centralizer_eq_of_splitCartan a hab
  obtain ⟨J, hJ⟩ := exists_element_centralizer_eq_of_splitCartan b hbb
  exact exists_compactIdentity_lieAdjoint_maps_splitCartan_of_regular
    θ hs hi ρ hρ hρi hρθ a b ha hb hab hbb H J hH hJ

end Langlands.RealCoveringGroups
