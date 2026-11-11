import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationScheme
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Solvability of cocharacter filtrations with torus specialization

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.RealCoveringGroups

/-- A group embedded in the matrices congruent to the identity in strictly
positive weight is solvable. -/
private theorem isSolvable_of_strictWeightMatrixRepresentation
    {U R : Type*} [Group U] [Ring R] {n : ℕ} (m : Fin n → ℤ)
    (ρ : U →* (Matrix (Fin n) (Fin n) R)ˣ) (hρ : Function.Injective ρ)
    (hs : ∀ x i j, m i ≤ m j → ((ρ x : Matrix (Fin n) (Fin n) R) - 1) i j = 0) :
    Group.IsSolvable U := by
  classical
  let M := Matrix (Fin n) (Fin n) R
  let A (x : U) : M := ρ x
  let F (k : ℤ) (X : M) := ∀ i j, m i - m j < k → X i j = 0
  have hFadd {k : ℤ} {X Y : M} (hx : F k X) (hy : F k Y) : F k (X + Y) := by
    intro i j hij
    change X i j + Y i j = 0
    rw [hx i j hij, hy i j hij, add_zero]
  have hFsub {k : ℤ} {X Y : M} (hx : F k X) (hy : F k Y) : F k (X - Y) := by
    intro i j hij
    change X i j - Y i j = 0
    rw [hx i j hij, hy i j hij, sub_zero]
  have hFneg {k : ℤ} {X : M} (hx : F k X) : F k (-X) := by
    intro i j hij
    change -(X i j) = 0
    rw [hx i j hij, neg_zero]
  have hFmul {k l : ℤ} {X Y : M} (hx : F k X) (hy : F l Y) : F (k + l) (X * Y) := by
    intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hia : m i - m a < k
    · rw [hx i a hia, zero_mul]
    · rw [hy a j (by omega), mul_zero]
  have hFone : F 0 (1 : M) := by
    intro i j hij
    apply Matrix.one_apply_ne
    intro he
    subst j
    omega
  have hstrict (x : U) : F 1 (A x - 1) := fun i j h ↦ hs x i j (by omega)
  have hA (x : U) : F 0 (A x) := by
    have hx : F 0 (A x - 1) := fun i j h ↦ hstrict x i j (by omega)
    simpa only [sub_add_cancel] using hFadd hx hFone
  have hAone : A 1 = 1 := by simp [A]
  have hAmul (x y : U) : A (x * y) = A x * A y := by simp [A]
  have hAinv (x : U) : A x * A x⁻¹ = 1 := by
    rw [← hAmul, mul_inv_cancel, hAone]
  let W (k : ℤ) : Subgroup U :=
    { carrier := {x | F k (A x - 1)}
      one_mem' := by
        change F k (A 1 - 1)
        rw [hAone, sub_self]
        intro i j _
        rfl
      mul_mem' := by
        intro x y hx hy
        change F k (A (x * y) - 1)
        have h := hFmul (show F k (A x - 1) from hx) (hA y)
        rw [add_zero] at h
        have he : A (x * y) - 1 = (A x - 1) * A y + (A y - 1) := by
          rw [hAmul, sub_mul, one_mul]
          abel
        rw [he]
        exact hFadd h hy
      inv_mem' := by
        intro x hx
        change F k (A x⁻¹ - 1)
        have h := hFmul (show F k (A x - 1) from hx) (hA x⁻¹)
        rw [add_zero] at h
        have he : A x⁻¹ - 1 = -((A x - 1) * A x⁻¹) := by
          rw [sub_mul, one_mul, hAinv, neg_sub]
        rw [he]
        exact hFneg h }
  have hW (k : ℤ) (hk : 1 ≤ k) : ⁅W k, W k⁆ ≤ W (k + 1) := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    change F (k + 1) (A ⁅x, y⁆ - 1)
    have he : A ⁅x, y⁆ - 1 =
        ((A x - 1) * (A y - 1) - (A y - 1) * (A x - 1)) * (A x⁻¹ * A y⁻¹) := by
      calc
        _ = (A x * A y - A y * A x) * (A x⁻¹ * A y⁻¹) := by
          rw [sub_mul, mul_assoc (A y) (A x), ← mul_assoc (A x) (A x⁻¹),
            hAinv, one_mul, hAinv]
          simp only [commutatorElement_def, hAmul, mul_assoc]
        _ = _ := by noncomm_ring
    rw [he]
    have h := hFmul
      (hFsub (hFmul (show F k (A x - 1) from hx) (show F k (A y - 1) from hy))
        (hFmul (show F k (A y - 1) from hy) (show F k (A x - 1) from hx)))
      (hFmul (hA x⁻¹) (hA y⁻¹))
    intro i j hij
    exact h i j (by omega)
  have hder (d : ℕ) : derivedSeries U d ≤ W ((d : ℤ) + 1) := by
    induction d with
    | zero =>
      intro x _
      exact hstrict x
    | succ d ih =>
      rw [derivedSeries_succ, Nat.cast_succ]
      exact (Subgroup.commutator_mono ih ih).trans (hW ((d : ℤ) + 1) (by omega))
  obtain ⟨b, hb⟩ := (Set.finite_range (fun ij : Fin n × Fin n ↦ m ij.1 - m ij.2)).bddAbove
  obtain ⟨d, hd⟩ := exists_nat_gt b
  refine ⟨⟨d, le_antisymm ?_ bot_le⟩⟩
  intro x hx
  change x = 1
  apply hρ
  apply Units.ext
  change A x = A 1
  rw [hAone, ← sub_eq_zero]
  ext i j
  have hij : m i - m j ≤ b := hb ⟨(i, j), rfl⟩
  exact (show F ((d : ℤ) + 1) (A x - 1) from hder d hx) i j (by omega)

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

local instance filtrationSolvableOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance filtrationSolvableGroup (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.CartesianMonoidalCategory in
set_option maxHeartbeats 1500000 in
/-- The points of a cocharacter filtration group with split torus
specialization are solvable over every real algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem isSolvable_cocharacterFiltration_points_of_splitTorus_specialization
    {G T : Grp (Over S)} [IsAffine G.X.left] {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    (m : Fin n → ℤ) (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (hT : IsSplitTorus ℝ T)
    (p : (P : Grp (Over S)) ⟶ T) (s : T ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i j : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ ((p ≫ s) ≫ P.arrow).hom.hom)) i j =
          if m i = m j then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i j
          else 0)
    (B : Type) [CommRing B] [Algebra ℝ B] :
    Group.IsSolvable (specOver ℝ B ⟶ (P : Grp (Over S)).X) := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject (p ≫ s) (0 : K ⟶ K)
  let X := specOver ℝ B
  let jU : (X ⟶ (U : Grp (Over S)).X) →* (X ⟶ K.X) :=
    ((yonedaGrp.map U.arrow).app (op X)).hom
  let jP : (X ⟶ K.X) →* (X ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op X)).hom
  let q : (X ⟶ K.X) →* (X ⟶ T.X) := ((yonedaGrp.map p).app (op X)).hom
  let ρ := (generalLinearPointHom G.X.left n B f).comp (jP.comp jU)
  have hρ : Function.Injective ρ :=
    (injective_generalLinearPointHom G.X.left n B f).comp
      ((subgroupSchemePoints_injective G P X).comp (subgroupSchemePoints_injective K U X))
  have hkernel := (cocharacterFiltrationScheme_specializationKernel f m P hP hpoints (p ≫ s) hr).2.2
  let : Group.IsSolvable (X ⟶ (U : Grp (Over S)).X) := by
    apply isSolvable_of_strictWeightMatrixRepresentation m ρ hρ
    intro x i j hij
    have hmem : jU x ∈ subgroupSchemePoints K U X :=
      (mem_subgroupSchemePoints_iff K U X _).mpr ⟨x, rfl⟩
    have h := (hkernel B (jU x)).mp hmem i j hij
    change (generalLinearPointHom G.X.left n B f (jU x ≫ P.arrow.hom.hom)) i j -
      (1 : Matrix (Fin n) (Fin n) B) i j = 0
    exact sub_eq_zero.mpr h
  let : Group.IsSolvable (X ⟶ T.X) := Group.isSolvable_of_comm (hT.points_mul_comm (X := X))
  apply Group.isSolvable_of_ker_le_range jU q
  intro x hx
  have hp : x ≫ p.hom.hom = 1 := hx
  have hmem : x ∈ subgroupSchemePoints K U X := by
    apply (mem_subgroupSchemePoints_equalizer_iff K (p ≫ s) (0 : K ⟶ K) X x).mpr
    have hzero : x ≫ (0 : K ⟶ K).hom.hom = 1 := by
      change x ≫ (toUnit _ ≫ η) = _
      rw [comp_toUnit_assoc]
      rfl
    rw [hzero, Grp.comp_hom_hom, ← Category.assoc, hp, MonObj.one_comp]
  exact (mem_subgroupSchemePoints_iff K U X x).mp hmem

end Langlands.RealCoveringGroups
