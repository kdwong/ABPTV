import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactDifferentialDerivedIdeal

/-!
# The original compact normalizer and full reductive fundamental Cartan

Home node: unitary_shimura.reductive_compact_normalizer.
The original split center is retained in the centralizer characterization.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

private theorem map_real_eq_of_complexified_map_eq
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    (a : LieSubalgebra ℝ U) (c : U ≃ₗ⁅ℝ⁆ U)
    (hmap : (complexifiedLieSubalgebra a).map (complexificationLieEquiv c).toLieHom =
      complexifiedLieSubalgebra a) : a.map c.toLieHom = a := by
  have hle : a.map c.toLieHom ≤ a := by
    rintro _ ⟨x, hx, rfl⟩
    have hxC : (1 : ℂ) ⊗ₜ[ℝ] x ∈ complexifiedLieSubalgebra a := by
      apply (mem_complexifiedLieSubalgebra_iff a _).mpr
      simpa only [complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
        show Complex.imLm 1 = (0 : ℝ) from rfl, one_smul, zero_smul] using
          (show x ∈ a ∧ (0 : U) ∈ a from ⟨hx, a.zero_mem⟩)
    have hy : complexificationLieEquiv c ((1 : ℂ) ⊗ₜ[ℝ] x) ∈
        complexifiedLieSubalgebra a := hmap ▸
      (show complexificationLieEquiv c ((1 : ℂ) ⊗ₜ[ℝ] x) ∈
        (complexifiedLieSubalgebra a).map (complexificationLieEquiv c).toLieHom from
          ⟨_, hxC, rfl⟩)
    rw [complexificationLieEquiv_tmul] at hy
    have h := ((mem_complexifiedLieSubalgebra_iff a _).mp hy).1
    change c x ∈ a
    simpa only [complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
      one_smul] using h
  apply LieSubalgebra.toSubmodule_injective
  change a.toSubmodule.map c.toLinearMap = a.toSubmodule
  exact Submodule.eq_of_le_of_finrank_le hle
    (LinearEquiv.finrank_map_eq c.toLinearEquiv a.toSubmodule).ge

/-- Preserving the fixed part preserves the full original reductive Cartan.

Blueprint: unitary_shimura.reductive_compact_normalizer
-/
theorem map_reductive_fundamentalCartan_eq_of_map_fixedPart_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ X : fixedLieSubalgebra θ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(X : L), Y⁆ = 0) ↔ (X : L) ∈ b)
    (c : L ≃ₗ⁅ℝ⁆ L)
    (hmap : (b ⊓ fixedLieSubalgebra θ).map c.toLieHom =
      b ⊓ fixedLieSubalgebra θ) : b.map c.toLieHom = b := by
  let t := b ⊓ fixedLieSubalgebra θ
  have ht : t.map c.toLieHom = t := hmap
  have hc := centralizes_fixedPart_iff_mem_of_reductive_selfCentralizing_fixedPart θ hZ hθ b hcent
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply (hc (c x)).mp
    intro y hy
    obtain ⟨z, hz, rfl⟩ : y ∈ t.map c.toLieHom := ht.symm ▸ hy
    change ⁅c x, c z⁆ = 0
    rw [← c.map_lie, (hc x).mpr hx z hz, map_zero]
  · intro x hx
    refine ⟨c.symm x, (hc (c.symm x)).mp ?_, c.apply_symm_apply x⟩
    intro y hy
    have hcy : c y ∈ t := ht ▸ (show c y ∈ t.map c.toLieHom from ⟨y, hy, rfl⟩)
    apply c.injective
    change c ⁅c.symm x, y⁆ = c 0
    rw [c.map_lie, c.apply_symm_apply, map_zero]
    exact (hc x).mpr hx (c y) hcy

variable {EG HG G EK HK K : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [T2Space K]

local notation "L" => GroupLieAlgebra IG G

attribute [local instance] finiteDimensionalGroupLieAlgebra

/-- Normalization of the original compact Cartan inverse image forces
normalization of the full original reductive fundamental Cartan.

Blueprint: unitary_shimura.reductive_compact_normalizer
-/
theorem reductive_ambientCartan_preserved_of_compactCartan_normalizes
    [HasCentralRadical ℝ L]
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (hr : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
      (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ X : fixedLieSubalgebra θ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(X : L), Y⁆ = 0) ↔ (X : L) ∈ b)
    (k : K) :
    let d := LieGroups.homLieHom p hp
    let a := b.comap d
    (complexifiedLieSubalgebra a).map
        (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)).toLieHom =
      complexifiedLieSubalgebra a →
    b.map (LieGroups.lieAdjointEquiv (I := IG) (p k)).toLieHom = b := by
  intro d a hmap
  let s := LieGroups.lieAdjointEquiv (I := IK) k
  let c := LieGroups.lieAdjointEquiv (I := IG) (p k)
  let t := b ⊓ fixedLieSubalgebra θ
  have hsa : a.map s.toLieHom = a := map_real_eq_of_complexified_map_eq a s hmap
  have hfixed (X : GroupLieAlgebra IK K) : d X ∈ fixedLieSubalgebra θ := by
    change d X ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨X, rfl⟩
  have ht : t.map c.toLieHom ≤ t := by
    rintro _ ⟨Y, hY, rfl⟩
    have hYr : Y ∈ LinearMap.range d.toLinearMap := by rw [hr]; exact hY.2
    obtain ⟨X, hX⟩ := hYr
    change d X = Y at hX
    have hXa : X ∈ a := by change d X ∈ b; rw [hX]; exact hY.1
    have hsX : s X ∈ a := hsa ▸ (show s X ∈ a.map s.toLieHom from ⟨X, hXa, rfl⟩)
    have he : d (s X) = c Y := by
      have h := LieGroups.homLieDifferential_adjoint p hp k X
      change d (s X) = c (d X) at h
      rwa [hX] at h
    change c Y ∈ b ∧ c Y ∈ fixedLieSubalgebra θ
    exact ⟨he ▸ (show d (s X) ∈ b from hsX), he ▸ hfixed (s X)⟩
  have htmap : t.map c.toLieHom = t := by
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le ht
      (LinearEquiv.finrank_map_eq c.toLinearEquiv t.toSubmodule).ge
  exact map_reductive_fundamentalCartan_eq_of_map_fixedPart_eq θ hZ hθ b hcent c htmap

end Langlands.RealCoveringGroups
