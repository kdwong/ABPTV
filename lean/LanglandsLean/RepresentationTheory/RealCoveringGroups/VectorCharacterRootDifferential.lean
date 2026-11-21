import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothVectorCharacterUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSpaceTransport

/-!
# Actual vector-character differentials on original root spaces

Conjugation invariance follows from the original exponential formula.
The original adjoint derivative then gives bracket vanishing. The
generalized root conclusion follows from actual shifted adjoint powers.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance vectorCharacterRootDifferentialRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section Differential

variable {E H G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency false in
/-- The actual original vector-character differential is invariant
under every actual original adjoint map.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem vectorCharacter_mfderiv_adjoint_invariant
    (f : G →* Multiplicative V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun g ↦ (f g).toAdd))
    (g : G) (X : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ, V) (fun g ↦ (f g).toAdd) 1
        (LieGroups.lieAdjoint (I := I) g X) =
      mfderiv I 𝓘(ℝ, V) (fun g ↦ (f g).toAdd) 1 X := by
  rw [← vectorCharacter_lieGroupExp_eq_mfderiv I f hf,
    ← vectorCharacter_lieGroupExp_eq_mfderiv I f hf]
  simp only [lieGroupExp_eq_lieExp]
  rw [LieGroups.lieExp_adjoint, f.map_mul, f.map_mul, f.map_inv]
  simp only [toAdd_mul, toAdd_inv]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- The original actual vector-character differential annihilates
brackets, using the original faithful infinitesimal linear realization.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem vectorCharacter_mfderiv_lie_eq_zero
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (R : G →* Aˣ) (hR : ContMDiff I 𝓘(ℝ, A) ∞ R)
    (hRd : Function.Injective (LieGroups.homLieDifferential
      (I := I) (J := 𝓘(ℝ, A)) R))
    (f : G →* Multiplicative V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun g ↦ (f g).toAdd))
    (Y X : GroupLieAlgebra I G) :
    mfderiv I 𝓘(ℝ, V) (fun g ↦ (f g).toAdd) 1 ⁅Y, X⁆ = 0 := by
  let D : E →L[ℝ] V := mvfderiv I (fun g ↦ (f g).toAdd) 1
  have hAd := (continuous_lieAdjoint_and_hasDerivAt_of_injective_differential
    R hR hRd).2 Y X
  have hd : HasDerivAt
      (fun t : ℝ ↦ D (LieGroups.lieAdjoint (I := I)
        (lieGroupExp (I := I) (t • Y)) X)) (D (⁅Y, X⁆ : GroupLieAlgebra I G)) 0 :=
    D.hasFDerivAt.comp_hasDerivAt 0 hAd
  have heq : (fun t : ℝ ↦ D (LieGroups.lieAdjoint (I := I)
        (lieGroupExp (I := I) (t • Y)) X)) = fun _ : ℝ ↦ D X := by
    funext t
    have h := vectorCharacter_mfderiv_adjoint_invariant I f hf
      (lieGroupExp (I := I) (t • Y)) X
    change D (LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Y)) X) = D X at h
    exact h
  rw [heq] at hd
  change D (⁅Y, X⁆ : GroupLieAlgebra I G) = 0
  exact hd.unique (hasDerivAt_const 0 (D X))

end Differential

section Algebraic

variable {L M V : Type*}
  [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [AddCommGroup V] [Module ℝ V]

/-- Bracket annihilation gives the actual scalar power formula for
every original shifted adjoint power.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem linearCharacter_shiftedAdjoint_pow
    (D : L →ₗ[ℝ] V) (hD : ∀ X Y : L, D ⁅X, Y⁆ = 0)
    (Y X : L) (c : ℝ) (k : ℕ) :
    D (((LieAlgebra.ad ℝ L Y - c • (1 : Module.End ℝ L)) ^ k) X) =
      (-c) ^ k • D X := by
  induction k with
  | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
  | succ k hk =>
    calc
      _ = (-c) • D (((LieAlgebra.ad ℝ L Y - c • (1 : Module.End ℝ L)) ^ k) X) := by
        rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.one_apply, LieAlgebra.ad_apply,
          map_sub, map_smul, hD, zero_sub, neg_smul]
      _ = _ := by rw [hk, smul_smul, pow_succ']

/-- A nonzero shifted adjoint eigenvalue forces vanishing of the
original bracket-annihilating linear character.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem linearCharacter_eq_zero_of_shiftedAdjoint_pow
    (D : L →ₗ[ℝ] V) (hD : ∀ X Y : L, D ⁅X, Y⁆ = 0)
    (Y X : L) (c : ℝ) (hc : c ≠ 0)
    (hk : ∃ k : ℕ, ((LieAlgebra.ad ℝ L Y - c • (1 : Module.End ℝ L)) ^ k) X = 0) :
    D X = 0 := by
  obtain ⟨k, hk⟩ := hk
  have heq := linearCharacter_shiftedAdjoint_pow D hD Y X c k
  rw [hk, map_zero] at heq
  exact (smul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hc))

/-- The actual ambient Lie homomorphism transports original shifted
adjoint powers without an assumption of surjectivity.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem lieHom_shiftedAdjoint_pow (j : L →ₗ⁅ℝ⁆ M)
    (Y X : L) (c : ℝ) (k : ℕ) :
    j (((LieAlgebra.ad ℝ L Y - c • (1 : Module.End ℝ L)) ^ k) X) =
      ((LieAlgebra.ad ℝ M (j Y) - c • (1 : Module.End ℝ M)) ^ k) (j X) := by
  induction k with
  | zero => rfl
  | succ k hk =>
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, LieAlgebra.ad_apply,
      map_sub, j.map_lie, map_smul, hk]

set_option backward.isDefEq.respectTransparency false in
/-- The original generalized ambient root equation annihilates the
original character differential through the actual injective inclusion.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem linearCharacter_eq_zero_of_ambient_rootSpace
    (D : L →ₗ[ℝ] V) (hD : ∀ X Y : L, D ⁅X, Y⁆ = 0)
    (j : L →ₗ⁅ℝ⁆ M) (hj : Function.Injective j)
    (a : LieSubalgebra ℝ M) [LieRing.IsNilpotent a]
    (H : a) (Y : L) (hY : j Y = (H : M))
    (χ : a → ℝ) (hχ : χ H ≠ 0) (X : L)
    (hX : j X ∈ rootSpace a χ) : D X = 0 := by
  apply linearCharacter_eq_zero_of_shiftedAdjoint_pow D hD Y X (χ H) hχ
  obtain ⟨k, hk⟩ := (mem_genWeightSpace M χ (j X)).mp hX H
  change ((LieAlgebra.ad ℝ M (H : M) - χ H • (1 : Module.End ℝ M)) ^ k) (j X) = 0 at hk
  refine ⟨k, hj ?_⟩
  rw [lieHom_shiftedAdjoint_pow, hY, map_zero]
  exact hk

end Algebraic

set_option backward.isDefEq.respectTransparency false in
/-- A linear character of a Borel Lie algebra vanishes on the full
positive-root sum of its ambient Lie algebra.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem linearCharacter_eq_zero_of_ambient_positive_root_sum
    {L U A : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [LieRing U] [LieAlgebra ℝ U]
    [AddCommGroup A] [Module ℝ A]
    (j : U →ₗ⁅ℝ⁆ L) (hj : Function.Injective j)
    (D : U →ₗ[ℝ] A) (hD : ∀ X Y : U, D ⁅X, Y⁆ = 0)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H₀ : a)
    (hB : j.toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule)) :
    ∀ Y : U, j Y ∈ (⨆ β : {β : a.root // 0 < β.1 H₀},
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule : Submodule ℝ L) → D Y = 0 := by
  let N : Submodule ℝ L :=
    ⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule
  have haB : a.toSubmodule ≤ j.toLinearMap.range := by rw [hB]; exact le_sup_left
  have hNB : N ≤ j.toLinearMap.range := by rw [hB]; exact le_sup_right
  obtain ⟨Y₀, hY₀⟩ := haB H₀.property
  have hY₀' : j Y₀ = (H₀ : L) := hY₀
  have hvanish : N ≤ D.ker.map j.toLinearMap := by
    refine iSup_le fun β X hX ↦ ?_
    have hXN : X ∈ N := (le_iSup_of_le β le_rfl :
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule ≤ N) hX
    obtain ⟨W, hW⟩ := hNB hXN
    change j W = X at hW
    have hroot : j W ∈ rootSpace a (β.1.1 : a → ℝ) := hW.symm ▸ hX
    exact ⟨W, linearCharacter_eq_zero_of_ambient_rootSpace D hD j hj a H₀ Y₀ hY₀'
      (β.1.1 : a → ℝ) (ne_of_gt β.property) W hroot, hW⟩
  intro Y hY
  obtain ⟨W, hW, hWY⟩ := hvanish hY
  exact hj hWY ▸ hW

end Langlands.RealCoveringGroups
