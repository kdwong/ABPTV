import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdealCartanConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredRootWeylConjugacy

/-!
# Original compact rotations and reflections inside an original ideal

Home node: unitary_shimura.original_ideal_compact_rotations.
Every conjugating element belongs to the original connected compact source.
The root homomorphisms and their ideal inclusions are unchanged.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalIdealCompactRotationsRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealCompactRotationsTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) (θQ : Q ≃ₗ⁅ℝ⁆ Q)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))

include hp hρ hρi hs hi hpf hrange hθincl in
/-- A cubic rotation in an original ideal is the actual adjoint action
of an element of the original connected compact source.

Blueprint: unitary_shimura.original_ideal_compact_rotations
-/
theorem exists_compact_ideal_adjoint_of_cubic (Z : Q) (hZ : θQ Z = Z) (t : ℝ) :
    ∃ (k : K) (c : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (c X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      (∀ X : Q, θQ (c X) = c (θQ X)) ∧
      ∀ X : Q, ⁅Z, ⁅Z, ⁅Z, X⁆⁆⁆ = -⁅Z, X⁆ →
        c X = X + Real.sin t • ⁅Z, X⁆ + (1 - Real.cos t) • ⁅Z, ⁅Z, X⁆⁆ := by
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  have hZd : (Z : L) ∈ LinearMap.range (LieGroups.homLieHom p hp).toLinearMap := by
    rw [hrange]
    apply (mem_fixedLieSubalgebra _ (Z : L)).mpr
    rw [← hθincl, hZ]
  obtain ⟨Y, hY⟩ := hZd
  change LieGroups.homLieHom p hp Y = (Z : L) at hY
  let k := lieGroupExp (I := IK) (t • Y)
  have hpk : p k = lieGroupExp (I := IG) (t • (Z : L)) := by
    rw [show k = lieGroupExp (I := IK) (t • Y) from rfl,
      lieGroupExp_naturality p hp]
    change lieGroupExp (I := IG) ((LieGroups.homLieHom p hp) (t • Y)) = _
    rw [map_smul, hY]
  let a := LieGroups.lieAdjointEquiv (I := IG) (p k)
  have hQa : Q.toLieSubalgebra.map a.toLieHom = Q.toLieSubalgebra := by
    apply LieSubalgebra.toSubmodule_injective
    exact lieAdjoint_map_ideal_eq_of_connected p hp ρ hρ hρi Q k
  let c : Q ≃ₗ⁅ℝ⁆ Q := a.ofSubalgebras Q.toLieSubalgebra Q.toLieSubalgebra hQa
  have hc (X : Q) : (c X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L) := rfl
  refine ⟨k, c, hc, ?_, ?_⟩
  · intro X
    apply Subtype.ext
    rw [hθincl, hc, hc]
    change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := IG) (p k) (X : L)) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
    change LieGroups.lieAdjoint (I := IG) (θ (p k))
        (mulAutDifferential θ hs hi (X : L)) =
      LieGroups.lieAdjoint (I := IG) (p k) (θQ X : L)
    rw [hpf k, ← hθincl]
  · intro X hX
    apply Subtype.ext
    have hraw : ⁅(Z : L), ⁅(Z : L), ⁅(Z : L), (X : L)⁆⁆⁆ = -⁅(Z : L), (X : L)⁆ :=
      congrArg (fun W : Q ↦ (W : L)) hX
    rw [hc, hpk, lieAdjoint_lieGroupExp_smul_eq_of_cubic ρ hρ hρi (Z : L) (X : L) hraw t]
    rfl

include hp hρ hρi hs hi hpf hrange hθincl in
/-- The original compact source realizes the quarter-angle bracket
rotation of a vector in an original ideal.

Blueprint: unitary_shimura.original_ideal_compact_rotations
-/
theorem exists_compact_ideal_adjoint_eq_half_bracket
    (Z X : Q) (hZ : θQ Z = Z) (hXX : ⁅Z, ⁅Z, X⁆⁆ = (-4 : ℝ) • X) :
    ∃ (k : K) (c : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ Y : Q, (c Y : L) = LieGroups.lieAdjoint (I := IG) (p k) (Y : L)) ∧
      (∀ Y : Q, θQ (c Y) = c (θQ Y)) ∧ c X = (2⁻¹ : ℝ) • ⁅Z, X⁆ := by
  let Z' : Q := (2⁻¹ : ℝ) • Z
  have hZ' : θQ Z' = Z' := by simp only [Z', map_smul, hZ]
  have hsq : ⁅Z', ⁅Z', X⁆⁆ = -X := by
    dsimp only [Z']
    simp only [smul_lie, lie_smul, hXX, smul_smul]
    module
  have hcube : ⁅Z', ⁅Z', ⁅Z', X⁆⁆⁆ = -⁅Z', X⁆ := by rw [hsq, lie_neg]
  obtain ⟨k, c, hc, hcomm, hrot⟩ := exists_compact_ideal_adjoint_of_cubic
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl Z' hZ' (Real.pi / 2)
  refine ⟨k, c, hc, hcomm, ?_⟩
  rw [hrot X hcube, Real.sin_pi_div_two, Real.cos_pi_div_two, hsq]
  dsimp only [Z']
  rw [smul_lie]
  module

variable [IsKilling ℝ Q]
  (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
  (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))

include hp hρ hρi hs hi hpf hrange hθincl ha hφ he hτ in
/-- The actual original compact adjoint action realizes the split root
reflection on the original Cartan inside the original ideal.

Blueprint: unitary_shimura.original_ideal_compact_rotations
-/
theorem exists_compact_ideal_root_reflection (β : a.root) :
    ∃ (k : K) (c : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (c X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      (∀ X : Q, θQ (c X) = c (θQ X)) ∧ a.map c.toLieHom = a ∧
      ∀ H : a, c (H : Q) = (H : Q) - β.1 H • ((IsKilling.coroot β.1 : a) : Q) := by
  let Z := normalizedRootGenerator (φ β)
  let Y : Q := (2⁻¹ : ℝ) • Z
  have hfix : θQ Z = Z := by
    simpa only [Z, normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
      (hτ β sl2CompactGenerator).symm
  have hYfix : θQ Y = Y := by simp only [Y, map_smul, hfix]
  obtain ⟨k, c, hc, hcomm, hrot⟩ := exists_compact_ideal_adjoint_of_cubic
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hθincl Y hYfix Real.pi
  have hreflection (h : a) :
      c (h : Q) = (h : Q) - β.1 h • ((IsKilling.coroot β.1 : a) : Q) := by
    let X := φ β sl2E
    let V := φ β sl2F
    let H := φ β sl2H
    have hZeq : Z = X - V := normalizedRootGenerator_eq (φ β)
    have ht : IsSl2Triple H X V := sl2Hom_imageTriple (φ β) (hφ β)
    have hHX : ⁅H, X⁆ = (2 : ℝ) • X := ht.lie_h_e_smul ℝ
    have hHV : ⁅H, V⁆ = -((2 : ℝ) • V) := ht.lie_lie_smul_f ℝ
    have hhX : ⁅(h : Q), X⁆ = β.1 h • X :=
      (mem_weightSpace (M := Q) _ _).mp (he β) h
    have hhV : ⁅(h : Q), V⁆ = -(β.1 h) • V := by
      have hv := cartan_root_hom_F_mem_rootSpace a θQ ha β (φ β) (he β) (hτ β)
      simpa only [V, Pi.neg_apply, LieSubalgebra.coe_bracket_of_module] using
        IsKilling.lie_eq_smul_of_mem_rootSpace hv h
    have hZH : ⁅Z, H⁆ = (-2 : ℝ) • (X + V) := by
      rw [hZeq, sub_lie, ← lie_skew X H, ← lie_skew V H, hHX, hHV]
      module
    have hZsum : ⁅Z, X + V⁆ = (2 : ℝ) • H := by
      rw [hZeq, lie_add, sub_lie, sub_lie, lie_self, lie_self, ht.lie_e_f,
        ← lie_skew V X, ht.lie_e_f]
      module
    have hZh : ⁅Z, (h : Q)⁆ = -(β.1 h) • (X + V) := by
      rw [hZeq, sub_lie, ← lie_skew X (h : Q), ← lie_skew V (h : Q), hhX, hhV]
      module
    have hZZh : ⁅Z, ⁅Z, (h : Q)⁆⁆ = (-(2 : ℝ) * β.1 h) • H := by
      rw [hZh, lie_smul, hZsum, smul_smul]
      module
    have hZZZh : ⁅Z, ⁅Z, ⁅Z, (h : Q)⁆⁆⁆ = (-4 : ℝ) • ⁅Z, (h : Q)⁆ := by
      rw [hZZh, lie_smul, hZH, hZh, smul_smul, smul_smul]
      module
    have hcube : ⁅Y, ⁅Y, ⁅Y, (h : Q)⁆⁆⁆ = -⁅Y, (h : Q)⁆ := by
      dsimp only [Y]
      rw [smul_lie, smul_lie, lie_smul, smul_lie, lie_smul, lie_smul, hZZZh]
      module
    have hH : H = ((IsKilling.coroot β.1 : a) : Q) :=
      cartan_root_hom_H_eq_coroot a θQ ha β (φ β) (hφ β) (he β) (hτ β)
    rw [hrot (h : Q) hcube, Real.sin_pi, Real.cos_pi, zero_smul, add_zero]
    dsimp only [Y]
    rw [smul_lie, smul_lie, lie_smul, hZZh, hH]
    module
  have hmap : a.map c.toLieHom = a := by
    apply le_antisymm
    · rintro _ ⟨H, hH, rfl⟩
      change c H ∈ a
      rw [hreflection ⟨H, hH⟩]
      exact a.sub_mem hH (a.smul_mem _ (IsKilling.coroot β.1).property)
    · intro H hH
      let H' : a := ⟨H - β.1 ⟨H, hH⟩ • ((IsKilling.coroot β.1 : a) : Q),
        a.sub_mem hH (a.smul_mem _ (IsKilling.coroot β.1).property)⟩
      refine ⟨H', H'.property, ?_⟩
      change c (H' : Q) = H
      rw [hreflection H']
      have hβ : β.1 H' = -β.1 ⟨H, hH⟩ := by
        change β.1 ((⟨H, hH⟩ : a) - β.1 ⟨H, hH⟩ • IsKilling.coroot β.1) = _
        rw [map_sub, map_smul, IsKilling.root_apply_coroot (a.isNonZero_coe_root β)]
        ring
      rw [hβ]
      dsimp only [H']
      module
  exact ⟨k, c, hc, hcomm, hmap, hreflection⟩

end Langlands.RealCoveringGroups
