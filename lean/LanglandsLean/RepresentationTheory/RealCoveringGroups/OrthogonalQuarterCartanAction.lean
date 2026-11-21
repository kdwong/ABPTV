import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl

/-! # The action of compact orthogonal matrices on a paired split Cartan -/

noncomputable section

open Matrix Module RootPairing

namespace Langlands.RealCoveringGroups

local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type _)

set_option backward.isDefEq.respectTransparency false in
/-- If conjugation by a compact block matrix acts on the split Cartan
through a linear map, the matrix lies in the compact normalizer and
its signed permutation acts by that linear map.

Blueprint: unitary_shimura.orthogonal_product_split_diagonal
-/
theorem exists_orthogonalSplitNormalizer_of_cartan_intertwines
    {J T V : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]
    [AddCommGroup V] [Module ℝ V]
    (e : J ↪ T) (x : V ≃ₗ[ℝ] (J → ℝ)) (R : V →ₗ[ℝ] V)
    (k : SO[T] × SO[J])
    (h : ∀ X, orthogonalProductBlockMatrix k *
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x X))
          (orthogonalProductSplitDiagonal e (x X))ᵀ 0 =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x (R X)))
        (orthogonalProductSplitDiagonal e (x (R X)))ᵀ 0 * orthogonalProductBlockMatrix k) :
    ∃ g : orthogonalProductSplitNormalizer e, g.val = k ∧
      ∀ X, signedCoordinateRepresentation (orthogonalProductSplitWeylAction e g) (x X) =
        x (R X) := by
  let D := orthogonalProductSplitDiagonal e
  have hp := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp k.1.property).1
  have hq := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp k.2.property).1
  have hq' := (Matrix.mem_orthogonalGroup_iff J ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp k.2.property).1
  have h₁ (X : V) : k.1.val * D (x X) * k.2.valᵀ = D (x (R X)) := by
    have hb : k.1.val * D (x X) = D (x (R X)) * k.2.val := by
      have hblock := congrArg Matrix.toBlocks₁₂ (h X)
      simpa [D, orthogonalProductBlockMatrix, Matrix.fromBlocks_multiply] using hblock
    rw [hb, Matrix.mul_assoc, hq', Matrix.mul_one]
  have hk : k ∈ orthogonalProductSplitNormalizer e := by
    apply (orthogonalProduct_mem_splitNormalizer_iff e k).mpr
    apply (orthogonalProduct_preserves_splitDiagonal_iff e _ _ hp hq).mp
    intro t i j hij
    obtain ⟨X, rfl⟩ := x.surjective t
    rw [← show D (x X) = orthogonalProductSplitDiagonal e (x X) from rfl, h₁]
    exact if_neg hij
  let g : orthogonalProductSplitNormalizer e := ⟨k, hk⟩
  refine ⟨g, rfl, fun X ↦ ?_⟩
  have heq := (orthogonalProductSplitWeylAction_apply e g (x X)).symm.trans (h₁ X)
  funext j
  have hj := congrArg (fun A : Matrix T J ℝ ↦ A (e j) j) heq
  simpa [D, orthogonalProductSplitDiagonal] using hj

set_option backward.isDefEq.respectTransparency false in
/-- If a signed permutation acts on the Cartan by a coroot reflection,
its action on the dual basis is the corresponding root reflection.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedBasisLinearEquiv_eq_rootReflection_of_coreflection
    {J ι V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (P : RootPairing ι ℝ (Dual ℝ V) V) (α : ι)
    (u : Basis J ℝ (Dual ℝ V)) (s : SignedPermutation J)
    (x : V → J → ℝ) (hx : ∀ i X, u i X = x X i)
    (h : ∀ X, signedCoordinateRepresentation s (x X) = x (P.coreflection α X))
    (hpair : P.toLinearMap = (LinearMap.id : Dual ℝ V →ₗ[ℝ] Dual ℝ V)) :
    signedBasisLinearEquiv u s = (RootPairing.Equiv.reflection P α).weightEquiv := by
  let R := P.coreflection α
  rw [RootPairing.Equiv.reflection_weightEquiv]
  apply LinearEquiv.toLinearMap_inj.mp
  apply u.ext
  intro i
  apply LinearMap.ext
  intro X
  obtain ⟨Y, rfl⟩ := R.surjective X
  change signedBasisLinearEquiv u s (u i) (R Y) = P.reflection α (u i) (R Y)
  have htwo : P.root α (P.coroot α) = 2 := by
    have hp := P.root_coroot_two α
    rw [hpair] at hp
    exact hp
  have href : P.reflection α (u i) (R Y) = u i Y := by
    change P.reflection α (u i) (P.coreflection α Y) = _
    rw [P.reflection_apply, P.coreflection_apply]
    change (u i - (P.toLinearMap.flip (P.coroot α) (u i)) • P.root α)
      (Y - P.toLinearMap (P.root α) Y • P.coroot α) = _
    rw [hpair]
    change (u i - (u i (P.coroot α)) • P.root α)
      (Y - P.root α Y • P.coroot α) = _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul, htwo]
    ring
  rw [href, signedBasisLinearEquiv_apply_basis, LinearMap.smul_apply, smul_eq_mul, hx]
  have hY := congrFun (h Y) (s.right i)
  rw [signedCoordinateRepresentation_apply, s.right.symm_apply_apply] at hY
  change _ * x (P.coreflection α Y) (s.right i) = u i Y
  rw [← hY, ← mul_assoc, hx]
  rcases Int.units_eq_one_or (s.left (s.right i)) with hs | hs <;> simp [hs]

end Langlands.RealCoveringGroups
