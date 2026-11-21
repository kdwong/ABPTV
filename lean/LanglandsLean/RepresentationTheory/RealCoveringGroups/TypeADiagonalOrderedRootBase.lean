import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrderedRootBase
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # The ordered simple roots in the trace-zero diagonal Cartan -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]

local notation "J" => Fin (n + 1)
local notation "M" => Matrix J J ℝ
local notation "L" => SpecialLinear.sl J ℝ

private def typeADiagonalCoordinate (D : V ≃ₗ⁅ℝ⁆ L) (p : J) :
    Module.Dual ℝ (typeADiagonalCartanIn D) where
  toFun H := (D H.val : M) p p
  map_add' H H' := by
    change (D (H.val + H'.val) : M) p p = _
    rw [map_add]
    rfl
  map_smul' r H := by
    change (D (r • H.val) : M) p p = _
    rw [map_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In trace-zero diagonal coordinates, the base of adjacent roots
has its prescribed order.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeADiagonalCartanIn_ordered_root_base
    [IsKilling ℝ V] (D : V ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ V) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a V]
    (hdiag : ∀ X : V, X ∈ a ↔ (D X : M).IsDiag) :
    ∃ (b : (IsKilling.rootSystem a).Base) (s : b.support ≃ Fin n),
      ∀ (i : b.support) (H : a),
        (i.val : a.root).1 H =
          (D H.val : M) (s i).castSucc (s i).castSucc -
            (D H.val : M) (s i).succ (s i).succ := by
  classical
  have ha : a = typeADiagonalCartanIn D := by
    ext X
    exact hdiag X
  subst a
  let A := typeADiagonalCartanIn D
  let P := IsKilling.rootSystem A
  let f := typeADiagonalCoordinate D
  let initialInterval (i : Fin n) (k : J) : ℝ := if k.val ≤ i.val then 1 else 0
  let mean (i : Fin n) : ℝ := (∑ k : J, initialInterval i k) / (n + 1 : ℝ)
  let d (i : Fin n) : J → ℝ := fun k ↦ initialInterval i k - mean i
  let m (i : Fin n) : L := ⟨diagonal (d i), by
    change (diagonal (d i)).trace = 0
    rw [trace_diagonal]
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mean]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne, sub_self]⟩
  let H (i : Fin n) : A := ⟨D.symm (m i), by
    change (D (D.symm (m i)) : M).IsDiag
    rw [D.apply_symm_apply]
    exact isDiag_diagonal _⟩
  have hH (i : Fin n) : (D (H i).val : M) = diagonal (d i) := by
    change (D (D.symm (m i)) : M) = _
    rw [D.apply_symm_apply]
  have hδ (i j : Fin n) : (f j.castSucc - f j.succ) (H i) =
      if i = j then 1 else 0 := by
    change (D (H i).val : M) j.castSucc j.castSucc -
      (D (H i).val : M) j.succ j.succ = _
    rw [hH, diagonal_apply_eq, diagonal_apply_eq]
    by_cases hij : i = j
    · subst j
      simp [d, initialInterval, Fin.val_castSucc, Fin.val_succ]
    · have hcmp : j.val + 1 ≤ i.val ↔ j.val ≤ i.val := by
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        omega
      simp [d, initialInterval, Fin.val_castSucc, Fin.val_succ, hij, hcmp]
  have hpair (i : Fin n) : i.castSucc ≠ i.succ := by
    intro he
    have h := congrArg Fin.val he
    simp at h
  choose β hβ using fun i ↦
    exists_typeADiagonalCartanIn_root_of_pair D i.castSucc i.succ (hpair i)
  have hroot (i : Fin n) : P.root (β i) = f i.castSucc - f i.succ :=
    LinearMap.ext fun H₀ ↦ hβ i H₀
  have hindep : LinearIndependent ℝ (P.root ∘ β) := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun i ↦ Module.Dual.eval ℝ A (H i))
    · intro i j hij
      change P.root (β j) (H i) = 0
      rw [hroot, hδ, if_neg hij]
    · intro i
      change P.root (β i) (H i) = 1
      rw [hroot, hδ, if_pos rfl]
  let s : Fin n ↪ A.root := ⟨β, fun _ _ h ↦ hindep.injective (congrArg P.root h)⟩
  have hall (α : A.root) : ∃ p q : J, P.root α = f p - f q := by
    obtain ⟨p, q, _, h⟩ := typeADiagonalCartanIn_root_coordinates D α
    exact ⟨p, q, LinearMap.ext h⟩
  obtain ⟨b, t, ht⟩ := exists_typeABase_of_ordered_root_differences P f s hroot hindep hall
  refine ⟨b, t, fun i H₀ ↦ ?_⟩
  rw [← ht i]
  exact hβ (t i) H₀

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The ordered adjacent roots have the type A Cartan matrix.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeADiagonalCartanIn_based_typeA
    [IsKilling ℝ V] (D : V ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ V) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a V]
    (hdiag : ∀ X : V, X ∈ a ↔ (D X : M).IsDiag) :
    ∃ (b : (IsKilling.rootSystem a).Base) (s : b.support ≃ Fin n),
      (∀ (i : b.support) (H : a),
        (i.val : a.root).1 H =
          (D H.val : M) (s i).castSucc (s i).castSucc -
            (D H.val : M) (s i).succ (s i).succ) ∧
      (∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j)) := by
  classical
  obtain ⟨b, s, hs⟩ := exists_typeADiagonalCartanIn_ordered_root_base D a hdiag
  refine ⟨b, s, hs, fun i j ↦ ?_⟩
  have hpair (k : Fin n) : k.castSucc ≠ k.succ := by
    intro he
    have h := congrArg Fin.val he
    simp at h
  have hc := typeADiagonalCartanIn_coroot_matrix D a hdiag (j : a.root)
    (s j).castSucc (s j).succ (hpair (s j)) (hs j)
  apply Int.cast_injective (α := ℝ)
  change algebraMap ℤ ℝ (b.cartanMatrixIn ℤ i j) = _
  rw [b.algebraMap_cartanMatrixIn_apply ℤ i j, IsKilling.rootSystem_pairing_apply, hs i, hc]
  let x := s i
  let y := s j
  change diagonal (Pi.single y.castSucc (1 : ℝ) - Pi.single y.succ 1) x.castSucc x.castSucc -
    diagonal (Pi.single y.castSucc (1 : ℝ) - Pi.single y.succ 1) x.succ x.succ =
    (CartanMatrix.A n x y : ℝ)
  simp only [diagonal_apply_eq, Pi.sub_apply, Pi.single_apply, CartanMatrix.A, Matrix.of_apply]
  split_ifs <;> (try norm_num) <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The ordered type A Weyl identification sends every swap to
the reflection for the corresponding coordinate difference.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem typeADiagonalCartanIn_weylEquiv_swap
    [IsKilling ℝ V] (D : V ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ V) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a V]
    (hdiag : ∀ X : V, X ∈ a ↔ (D X : M).IsDiag)
    (b : (IsKilling.rootSystem a).Base) (s : b.support ≃ Fin n)
    (hs : ∀ (i : b.support) (H : a), (i.val : a.root).1 H =
      (D H.val : M) (s i).castSucc (s i).castSucc - (D H.val : M) (s i).succ (s i).succ)
    (u : Equiv.Perm J ≃* (IsKilling.rootSystem a).weylGroup)
    (hu : ∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) (i : a.root))
    (α : a.root) (p q : J) (hpq : p ≠ q)
    (hα : ∀ H : a, α.1 H = (D H.val : M) p p - (D H.val : M) q q) :
    u (Equiv.swap p q) = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α := by
  classical
  have ha : a = typeADiagonalCartanIn D := by
    ext X
    exact hdiag X
  subst a
  let A := typeADiagonalCartanIn D
  let P := IsKilling.rootSystem A
  let f := typeADiagonalCoordinate D
  have hreflect (β : A.root) (x y : J) (hxy : x ≠ y)
      (hβ : ∀ H : A, β.1 H = (D H.val : M) x x - (D H.val : M) y y) (j : J) :
      RootPairing.weylGroup.ofIdx P β • f j = f (Equiv.swap x y j) := by
    have hroot : P.root β = f x - f y := LinearMap.ext hβ
    have hc := typeADiagonalCartanIn_coroot_matrix D A hdiag β x y hxy hβ
    change P.reflection β (f j) = _
    rw [P.reflection_apply, hroot]
    change f j - f j (IsKilling.coroot β.1) • (f x - f y) = _
    have hj : f j (IsKilling.coroot β.1) =
        (Pi.single x 1 : J → ℝ) j - (Pi.single y 1 : J → ℝ) j := by
      change (D (IsKilling.coroot β.1).val : M) j j = _
      simp only [hc, diagonal_apply_eq, Pi.sub_apply]
    rw [hj, Equiv.swap_apply_def]
    by_cases hjx : j = x
    · subst j
      simp [Pi.single_apply, hxy, hxy.symm]
    by_cases hjy : j = y
    · subst j
      simp only [Pi.single_apply, if_neg hxy, if_neg hxy.symm, if_pos rfl, zero_sub]
      change f y - (-1 : ℝ) • (f x - f y) = f x
      module
    · simp [Pi.single_apply, hjx, hjy, Ne.symm hjx, Ne.symm hjy]
  let T : Submonoid (Equiv.Perm J) := {
    carrier := {σ | ∀ j : J, u σ • f j = f (σ j)}
    one_mem' := fun j ↦ by simp
    mul_mem' := by
      intro σ τ hσ hτ j
      change u (σ * τ) • f j = f (σ (τ j))
      rw [map_mul, mul_smul, hτ j, hσ (τ j)] }
  have hT : (⊤ : Submonoid (Equiv.Perm J)) ≤ T := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    let i := s.symm k
    have hi : s i = k := s.apply_symm_apply k
    have hne : (s i).castSucc ≠ (s i).succ := by
      intro he
      have h := congrArg Fin.val he
      simp at h
    have h := fun j ↦ hreflect (i : A.root) (s i).castSucc (s i).succ hne (hs i) j
    change ∀ j, u (Equiv.swap k.castSucc k.succ) • f j = f (Equiv.swap k.castSucc k.succ j)
    rw [← hi, hu i]
    exact h
  have hact (σ : Equiv.Perm J) (j : J) : u σ • f j = f (σ j) :=
    hT (Submonoid.mem_top σ) j
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on (RootPairing.IsRootSystem.span_root_eq_top (P := P))
  rintro _ ⟨β, rfl⟩
  obtain ⟨x, y, _, hβ⟩ := typeADiagonalCartanIn_root_coordinates D β
  have hroot : P.root β = f x - f y := LinearMap.ext hβ
  change u (Equiv.swap p q) • P.root β = RootPairing.weylGroup.ofIdx P α • P.root β
  rw [hroot, smul_sub, smul_sub, hact, hact, hreflect α p q hpq hα, hreflect α p q hpq hα]

end Langlands.RealCoveringGroups
