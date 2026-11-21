import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard coordinate root sets of types B, C, D, and F4

Home node: `root_data.standard_coordinate_root_sets`.
The coordinate sets are sets of vectors relative to a given real basis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Classical
open Module

namespace Langlands.RootData

variable {I V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The standard B root set consists of the signed basis vectors and the
signed sums of two distinct basis vectors.

Blueprint: root_data.standard_coordinate_root_sets
-/
def rootSetB (e : Basis I ℝ V) : Set V :=
  {x | (∃ i ε, (ε = (1 : ℝ) ∨ ε = -1) ∧ x = ε • e i) ∨
    ∃ i j, i ≠ j ∧ ∃ ε η : ℝ, (ε = 1 ∨ ε = -1) ∧
      (η = 1 ∨ η = -1) ∧ x = ε • e i + η • e j}

/-- The standard C root set consists of twice the signed basis vectors and
the signed sums of two distinct basis vectors.

Blueprint: root_data.standard_coordinate_root_sets
-/
def rootSetC (e : Basis I ℝ V) : Set V :=
  {x | (∃ i ε, (ε = (1 : ℝ) ∨ ε = -1) ∧ x = (2 * ε) • e i) ∨
    ∃ i j, i ≠ j ∧ ∃ ε η : ℝ, (ε = 1 ∨ ε = -1) ∧
      (η = 1 ∨ η = -1) ∧ x = ε • e i + η • e j}

/-- The standard D root set consists of the signed sums of two distinct
basis vectors.

Blueprint: root_data.standard_coordinate_root_sets
-/
def rootSetD (e : Basis I ℝ V) : Set V :=
  {x | ∃ i j, i ≠ j ∧ ∃ ε η : ℝ, (ε = 1 ∨ ε = -1) ∧
    (η = 1 ∨ η = -1) ∧ x = ε • e i + η • e j}

/-- The standard F4 root set is the union of the standard B4 root set and
the half-sums of the four basis vectors with independent signs.

Blueprint: root_data.standard_coordinate_root_sets
-/
def rootSetF4 (e : Basis (Fin 4) ℝ V) : Set V :=
  rootSetB e ∪ {x | ∃ ε : Fin 4 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    x = (1 / 2 : ℝ) • ∑ i, ε i • e i}

private theorem form_self_signed_basis
    (B : LinearMap.BilinForm ℝ V) (e : Basis I ℝ V) (c : ℝ)
    (he : ∀ i j, B (e i) (e j) = if i = j then c else 0)
    (i : I) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : B (ε • e i) (ε • e i) = c := by
  rcases hε with rfl | rfl <;> simp [map_smul, LinearMap.smul_apply, he]

private theorem form_self_signed_pair
    (B : LinearMap.BilinForm ℝ V) (e : Basis I ℝ V) (c : ℝ)
    (he : ∀ i j, B (e i) (e j) = if i = j then c else 0)
    (i j : I) (hij : i ≠ j) (ε η : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1) :
    B (ε • e i + η • e j) (ε • e i + η • e j) = 2 * c := by
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he, hij, hij.symm] <;>
    ring

/-- In orthogonal coordinates of squared length c, every B root has squared
length at most twice c.

Blueprint: root_data.standard_coordinate_root_sets
-/
theorem form_self_le_of_mem_rootSetB
    (B : LinearMap.BilinForm ℝ V) (e : Basis I ℝ V) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ i j, B (e i) (e j) = if i = j then c else 0)
    {x : V} (hx : x ∈ rootSetB e) : B x x ≤ 2 * c := by
  rcases hx with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
  · rw [form_self_signed_basis B e c he i ε hε]
    linarith
  · exact (form_self_signed_pair B e c he i j hij ε η hε hη).le

/-- In orthogonal coordinates of squared length c, every C root has squared
length at most four times c.

Blueprint: root_data.standard_coordinate_root_sets
-/
theorem form_self_le_of_mem_rootSetC
    (B : LinearMap.BilinForm ℝ V) (e : Basis I ℝ V) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ i j, B (e i) (e j) = if i = j then c else 0)
    {x : V} (hx : x ∈ rootSetC e) : B x x ≤ 4 * c := by
  rcases hx with ⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩
  · rcases hε with rfl | rfl <;>
      simp [map_smul, LinearMap.smul_apply, he] <;> linarith
  · rw [form_self_signed_pair B e c he i j hij ε η hε hη]
    linarith

/-- In orthogonal coordinates of squared length c, every F4 root has squared
length at most twice c.

Blueprint: root_data.standard_coordinate_root_sets
-/
theorem form_self_le_of_mem_rootSetF4
    (B : LinearMap.BilinForm ℝ V) (e : Basis (Fin 4) ℝ V) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ i j, B (e i) (e j) = if i = j then c else 0)
    {x : V} (hx : x ∈ rootSetF4 e) : B x x ≤ 2 * c := by
  rcases hx with hx | ⟨ε, hε, rfl⟩
  · apply form_self_le_of_mem_rootSetB B e c hc ?_ hx
    intro i j
    by_cases hij : i = j <;> simpa [hij] using he i j
  · have hsq (i : Fin 4) : ε i * ε i = 1 := by
      rcases hε i with h | h <;> rw [h] <;> norm_num
    have hsum : B (∑ i, ε i • e i) (∑ i, ε i • e i) = 4 * c := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he]
      simp [← mul_assoc, hsq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hsum]
    change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (4 * c)) ≤ 2 * c
    linarith

end Langlands.RootData
