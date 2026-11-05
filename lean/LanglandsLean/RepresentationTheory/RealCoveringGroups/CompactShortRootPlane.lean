import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan

/-!
# Compact vectors and centralizers in a short-root plane

The home entry is `unitary_shimura.highest_weight_spectral_comparison`.
The prescribed normalized short-root generators give the compact complex
vector needed to detect a compact imaginary coroot. Their centralizers
are compared with a strongly orthogonal family of long roots.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule RootPairing

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- Two fixed compact generators with the rank-two double-bracket identities
supply a nonzero fixed complex vector of coroot weight minus two.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_fixed_minus_two_eigenvector_of_compact_plane
    (θ : L ≃ₗ⁅ℝ⁆ L) (A B : L) (hA : A ≠ 0) (hθA : θ A = A) (hθB : θ B = B)
    (hAA : ⁅A, ⁅A, B⁆⁆ = (-4 : ℝ) • B)
    (hBB : ⁅B, ⁅B, A⁆⁆ = (-4 : ℝ) • A) :
    let D := (2⁻¹ : ℝ) • ⁅A, B⁆
    ∃ x : ℂ ⊗[ℝ] L, x ≠ 0 ∧ complexificationLieEquiv θ x = x ∧
      ⁅Complex.I ⊗ₜ[ℝ] D, x⁆ = (-2 : ℂ) • x ∧
      ∀ z : ℂ ⊗[ℝ] L, ⁅z, (1 : ℂ) ⊗ₜ[ℝ] A⁆ = 0 →
        ⁅z, (1 : ℂ) ⊗ₜ[ℝ] B⁆ = 0 → ⁅z, x⁆ = 0 := by
  intro D
  have hDA : ⁅D, A⁆ = (2 : ℝ) • B := by
    dsimp only [D]
    rw [smul_lie, ← lie_skew ⁅A, B⁆ A, hAA]
    module
  have hBA : ⁅B, ⁅A, B⁆⁆ = (4 : ℝ) • A := by
    rw [← lie_skew A B, lie_neg, hBB]
    module
  have hDB : ⁅D, B⁆ = (-2 : ℝ) • A := by
    dsimp only [D]
    rw [smul_lie, ← lie_skew ⁅A, B⁆ B, hBA]
    module
  let x := (1 : ℂ) ⊗ₜ[ℝ] A - Complex.I ⊗ₜ[ℝ] B
  let re : (ℂ ⊗[ℝ] L) →ₗ[ℝ] L :=
    (TensorProduct.lid ℝ L).toLinearMap.comp (TensorProduct.map Complex.reLm LinearMap.id)
  have hre (z : ℂ) (v : L) : re (z ⊗ₜ[ℝ] v) = z.re • v := by
    simp [re, Complex.reLm]
  have hxne : x ≠ 0 := by
    intro h
    have hpart := congrArg re h
    have hpart' : A = 0 := by
      simpa only [x, map_sub, hre, Complex.one_re, Complex.I_re, one_smul,
        zero_smul, sub_zero, map_zero] using hpart
    exact hA hpart'
  refine ⟨x, hxne, ?_, ?_, ?_⟩
  · dsimp only [x]
    rw [map_sub, complexificationLieEquiv_tmul, complexificationLieEquiv_tmul, hθA, hθB]
  · dsimp only [x]
    rw [lie_sub (Complex.I ⊗ₜ[ℝ] D) ((1 : ℂ) ⊗ₜ[ℝ] A) (Complex.I ⊗ₜ[ℝ] B)]
    simp only [LieAlgebra.ExtendScalars.bracket_tmul,
      mul_one, Complex.I_mul_I, hDA, hDB, TensorProduct.tmul_smul, smul_sub]
    norm_num [TensorProduct.smul_tmul', TensorProduct.neg_tmul]
    abel
  · intro z hzA hzB
    dsimp only [x]
    have hI : Complex.I ⊗ₜ[ℝ] B = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] B) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [lie_sub z ((1 : ℂ) ⊗ₜ[ℝ] A) (Complex.I ⊗ₜ[ℝ] B), hI,
      lie_smul Complex.I z ((1 : ℂ) ⊗ₜ[ℝ] B), hzA, hzB, smul_zero, sub_self]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The normalized short-string bracket identities hold in both orders of
the orthogonal short roots, with the prescribed generators at every root.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_brackets_normalizedShortGenerators_both
    [FiniteDimensional ℝ L] [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsNotG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (γ α u v : a.root)
    (hu : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (hv : (v.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2) (hvγ : v.1 (IsKilling.coroot γ.1) = -2)
    (huα : u.1 (IsKilling.coroot α.1) = 2) (hvα : v.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) (hαv : α.1 (IsKilling.coroot v.1) = 1) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ r s : ℝ, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
      ⁅Z γ, Z α⁆ = (2 * r) • Z u - (2 * s) • Z v ∧
      ⁅Z γ, ⁅Z γ, Z α⁆⁆ = (-4 : ℝ) • Z α ∧
      ⁅Z α, ⁅Z α, Z γ⁆⁆ = (-4 : ℝ) • Z γ := by
  let P := IsKilling.rootSystem a
  let v' := P.reflectionPerm v v
  have hv' : (v'.1 : a →ₗ[ℝ] ℝ) = -(v.1 : a →ₗ[ℝ] ℝ) := by
    change P.root (P.reflectionPerm v v) = -P.root v
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hc' : IsKilling.coroot v'.1 = -IsKilling.coroot v.1 := by
    change P.coroot (P.reflectionPerm v v) = -P.coroot v
    rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
  have hu' : (u.1 : a →ₗ[ℝ] ℝ) = (α.1 : a →ₗ[ℝ] ℝ) + (γ.1 : a →ₗ[ℝ] ℝ) := by
    rw [hu, add_comm]
  have hvrel : (v'.1 : a →ₗ[ℝ] ℝ) = -(α.1 : a →ₗ[ℝ] ℝ) + (γ.1 : a →ₗ[ℝ] ℝ) := by
    rw [hv', hv]
    abel
  have hv'α : v'.1 (IsKilling.coroot α.1) = -2 := by
    change (v'.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot α.1) = -2
    rw [hv', LinearMap.neg_apply]
    change -v.1 (IsKilling.coroot α.1) = -2
    rw [hvα]
  have hv'γ : v'.1 (IsKilling.coroot γ.1) = 2 := by
    change (v'.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot γ.1) = 2
    rw [hv', LinearMap.neg_apply]
    change -v.1 (IsKilling.coroot γ.1) = 2
    rw [hvγ, neg_neg]
  have hγu : γ.1 (IsKilling.coroot u.1) = 1 := by
    have h := DFunLike.congr_fun hu (IsKilling.coroot u.1)
    have hs := IsKilling.root_apply_coroot (a.isNonZero_coe_root u)
    change u.1 (IsKilling.coroot u.1) =
      γ.1 (IsKilling.coroot u.1) + α.1 (IsKilling.coroot u.1) at h
    linarith
  have hγv : γ.1 (IsKilling.coroot v.1) = -1 := by
    have h := DFunLike.congr_fun hv (IsKilling.coroot v.1)
    have hs := IsKilling.root_apply_coroot (a.isNonZero_coe_root v)
    change v.1 (IsKilling.coroot v.1) =
      -γ.1 (IsKilling.coroot v.1) + α.1 (IsKilling.coroot v.1) at h
    linarith
  have hγv' : γ.1 (IsKilling.coroot v'.1) = 1 := by
    change (γ.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot v'.1) = 1
    rw [hc', map_neg]
    change -γ.1 (IsKilling.coroot v.1) = 1
    rw [hγv, neg_neg]
  obtain ⟨r, s, hr, hs, hbr, hAA⟩ :=
    exists_brackets_normalizedShortGenerators a θ hθ ha φ hφ he hτ γ α u v
      hu hv huγ hvγ huα hvα hαu hαv
  obtain ⟨_, _, _, _, _, hBB⟩ :=
    exists_brackets_normalizedShortGenerators a θ hθ ha φ hφ he hτ α γ u v'
      hu' hvrel huα hv'α huγ hv'γ hγu hγv'
  exact ⟨r, s, hr, hs, hbr, hAA, hBB⟩

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed short-root generators determine a fixed nonzero vector of
weight minus two for the signed sum of the two long compact generators.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_fixed_eigenvector_of_normalizedShortGenerators
    [FiniteDimensional ℝ L] [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsNotG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (γ α u v : a.root)
    (hu : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (hv : (v.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2) (hvγ : v.1 (IsKilling.coroot γ.1) = -2)
    (huα : u.1 (IsKilling.coroot α.1) = 2) (hvα : v.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) (hαv : α.1 (IsKilling.coroot v.1) = 1) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ r s : ℝ, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
      ∃ x : ℂ ⊗[ℝ] L, x ≠ 0 ∧ complexificationLieEquiv θ x = x ∧
        ⁅Complex.I ⊗ₜ[ℝ] (r • Z u - s • Z v), x⁆ = (-2 : ℂ) • x ∧
        ∀ z : ℂ ⊗[ℝ] L, ⁅z, (1 : ℂ) ⊗ₜ[ℝ] Z γ⁆ = 0 →
          ⁅z, (1 : ℂ) ⊗ₜ[ℝ] Z α⁆ = 0 → ⁅z, x⁆ = 0 := by
  intro Z
  obtain ⟨r, s, hr, hs, hbr, hAA, hBB⟩ :=
    exists_brackets_normalizedShortGenerators_both a θ hθ ha φ hφ he hτ γ α u v
      hu hv huγ hvγ huα hvα hαu hαv
  have hfix (j : a.root) : θ (Z j) = Z j := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
      (hτ j sl2CompactGenerator).symm
  obtain ⟨x, hx, hθx, hDx, hcent⟩ :=
    exists_fixed_minus_two_eigenvector_of_compact_plane θ (Z γ) (Z α)
      (normalizedRootGenerator_ne_zero (φ γ) (hφ γ)) (hfix γ) (hfix α) hAA hBB
  have hD : (2⁻¹ : ℝ) • ⁅Z γ, Z α⁆ = r • Z u - s • Z v := by
    rw [hbr]
    module
  rw [hD] at hDx
  exact ⟨r, s, hr, hs, x, hx, hθx, hDx, hcent⟩

section OrthogonalPlane

variable [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A normalized generator supported in the plane of two selected long roots
centralizes the common root kernel and the other selected generators.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem normalizedRootGenerator_centralizes_orthogonal_plane_complement
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, B.rootLength δ ≤ B.rootLength j)
    (u v χ : a.root) (hu : u ∈ S) (hv : v ∈ S)
    (hplane : ∃ r s : ℝ, (χ.1 : a →ₗ[ℝ] ℝ) =
      r • (u.1 : a →ₗ[ℝ] ℝ) + s • (v.1 : a →ₗ[ℝ] ℝ)) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    (∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      ⁅(w : L), Z χ⁆ = 0) ∧
      ∀ j ∈ S, j ≠ u → j ≠ v → ⁅Z j, Z χ⁆ = 0 := by
  classical
  intro Z
  obtain ⟨r, s, hχ⟩ := hplane
  let P := IsKilling.rootSystem a
  let E (j : a.root) := φ j sl2E
  let F (j : a.root) := φ j sl2F
  have hE (j : a.root) : E j ∈ rootSpace a (j.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace L _ (he j)
  have hF (j : a.root) : F j ∈ rootSpace a (-(j.1 : a → ℝ)) :=
    cartan_root_hom_F_mem_rootSpace a θ ha j (φ j) (he j) (hτ j)
  have hZ (j : a.root) : Z j = E j - F j := normalizedRootGenerator_eq (φ j)
  have horth (i : a.root) (hi : i ∈ S) (j : a.root) (hj : j ∈ S) (hne : i ≠ j) :
      i.1 (IsKilling.coroot j.1) = 0 := by
    obtain ⟨hn, hnopp, hadd, hsub⟩ := hS hi hj hne
    exact P.pairing_eq_zero_of_add_notMem_of_sub_notMem hn hnopp hadd hsub
  constructor
  · intro w hw
    have huw : u.1 w = 0 := (Submodule.mem_iInf _).mp hw ⟨u, hu⟩
    have hvw : v.1 w = 0 := (Submodule.mem_iInf _).mp hw ⟨v, hv⟩
    have hχw : χ.1 w = 0 := by
      change (χ.1 : a →ₗ[ℝ] ℝ) w = 0
      rw [hχ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      change r • u.1 w + s • v.1 w = 0
      rw [huw, hvw, smul_zero, smul_zero, add_zero]
    have hwE : ⁅(w : L), E χ⁆ = χ.1 w • E χ :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hE χ) w
    have hwF : ⁅(w : L), F χ⁆ = (-χ.1 w) • F χ :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hF χ) w
    rw [hZ, lie_sub, hwE, hwF]
    simp [hχw]
  · intro j hj hju hjv
    have hχj : P.root χ (IsKilling.coroot j.1) = 0 := by
      change (χ.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot j.1) = 0
      rw [hχ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      change r • u.1 (IsKilling.coroot j.1) + s • v.1 (IsKilling.coroot j.1) = 0
      rw [horth u hu j hj (Ne.symm hju), horth v hv j hj (Ne.symm hjv),
        smul_zero, smul_zero, add_zero]
    have hstrong : P.IsStronglyOrthogonal j χ :=
      isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B ⊤ j χ
        (fun δ _ ↦ hmax j hj δ) (by trivial) (by trivial) hχj
    obtain ⟨hee, hef, hfe, hff⟩ := lie_eq_zero_of_stronglyOrthogonal_rootSpaces a j χ
      hstrong (hE j) (hF j) (hE χ) (hF χ)
    rw [hZ, hZ, sub_lie, lie_sub, lie_sub, hee, hef, hfe, hff]
    simp


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- For the simultaneous Cayley transform, the compact eigenvector from the
prescribed short-root generators centralizes the common kernel of the two
transported long-root functionals.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_fixed_eigenvector_centralizing_commonRootKernel_of_cayley
    [LieAlgebra.IsSemisimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsNotG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ)
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hmax : ∀ j ∈ S, ∀ δ, B.rootLength δ ≤ B.rootLength j)
    (γ α u v : a.root) (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
    (hu : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (hv : (v.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2) (hvγ : v.1 (IsKilling.coroot γ.1) = -2)
    (huα : u.1 (IsKilling.coroot α.1) = 2) (hvα : v.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) (hαv : α.1 (IsKilling.coroot v.1) = 1)
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hcU : ∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)) = (1 : ℂ) ⊗ₜ[ℝ] (w : L))
    (hcH : ∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) =
      Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ j)) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    let aC := complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
    ∀ p q : bC →ₗ[ℂ] ℂ,
      (∀ w : a, ∀ hw : (1 : ℂ) ⊗ₜ[ℝ] (w : L) ∈ aC,
        p (e ⟨_, hw⟩) = (u.1 w : ℂ)) →
      (∀ w : a, ∀ hw : (1 : ℂ) ⊗ₜ[ℝ] (w : L) ∈ aC,
        q (e ⟨_, hw⟩) = (v.1 w : ℂ)) →
      ∃ r s : ℝ, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
        ∃ x : ℂ ⊗[ℝ] L, x ≠ 0 ∧ complexificationLieEquiv θ x = x ∧
          ⁅Complex.I ⊗ₜ[ℝ] (r • Z u - s • Z v), x⁆ = (-2 : ℂ) • x ∧
          ∀ z : bC, p z = 0 → q z = 0 → ⁅(z : ℂ ⊗[ℝ] L), x⁆ = 0 := by
  intro Z aC bC e p q hp hq
  obtain ⟨r, s, hr, hs, x, hx, hθx, hDx, hcent⟩ :=
    exists_fixed_eigenvector_of_normalizedShortGenerators a θ hθ ha φ hφ he hτ γ α u v
      hu hv huγ hvγ huα hvα hαu hαv
  have hZcent (χ : a.root) (hplane : ∃ r s : ℝ, (χ.1 : a →ₗ[ℝ] ℝ) =
      r • (u.1 : a →ₗ[ℝ] ℝ) + s • (v.1 : a →ₗ[ℝ] ℝ)) :
      ∀ z : bC, p z = 0 → q z = 0 →
        ⁅(z : ℂ ⊗[ℝ] L), (1 : ℂ) ⊗ₜ[ℝ] Z χ⁆ = 0 := by
    obtain ⟨hU, hJ⟩ := normalizedRootGenerator_centralizes_orthogonal_plane_complement
      a θ ha φ he hτ B S hS hmax u v χ huS hvS hplane
    apply centralizes_commonRootKernel_of_cayley a S hS u v huS hvS huv c p q hp hq
      ((1 : ℂ) ⊗ₜ[ℝ] Z χ)
    · intro w hw
      have hU₀ : ⁅(w : L), Z χ⁆ = 0 := hU w hw
      rw [hcU w hw, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        hU₀, TensorProduct.tmul_zero]
    · intro j hj hju hjv
      have hJ₀ : ⁅normalizedRootGenerator (φ j), Z χ⁆ = 0 := hJ j hj hju hjv
      rw [hcH j hj, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
        hJ₀, TensorProduct.tmul_zero]
  refine ⟨r, s, hr, hs, x, hx, hθx, hDx, ?_⟩
  intro z hpz hqz
  apply hcent (z : ℂ ⊗[ℝ] L)
  · apply hZcent γ _ z hpz hqz
    refine ⟨(2⁻¹ : ℝ), -(2⁻¹ : ℝ), ?_⟩
    rw [hu, hv]
    module
  · apply hZcent α _ z hpz hqz
    refine ⟨(2⁻¹ : ℝ), (2⁻¹ : ℝ), ?_⟩
    rw [hu, hv]
    module


end OrthogonalPlane

end Langlands.RealCoveringGroups
