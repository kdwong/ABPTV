import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RepresentationTheory.Subrepresentation

/-! # The compact orbit of an isotropic exterior tensor square

The home node is unitary_shimura.exterior_tensor_compact_orbit.
-/

noncomputable section

open Module Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "K" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])

/-- The subgroup of coordinate signs whose product is one.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def determinantOneDiagonalSigns (ι : Type*) [Fintype ι] : Subgroup (ι → ℤˣ) :=
  (show (ι → ℤˣ) →* ℤˣ from
    { toFun := fun d ↦ ∏ i, d i
      map_one' := by simp
      map_mul' := fun d e ↦ by exact Finset.prod_mul_distrib }).ker

local notation "D" => (determinantOneDiagonalSigns ι : Type _)

/-- A determinant-one coordinate sign family acts by its real diagonal matrix.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def diagonalSignsToSpecialOrthogonal : D →* K where
  toFun d :=
    ⟨Matrix.diagonal (fun i ↦ ((d.val i : ℤ) : ℝ)),
      ((specialOrthogonal_commute_positive_diagonal_iff _).mpr ⟨d.val, d.property, rfl⟩).1⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : ι ↦ ((↑(1 : ℤˣ) : ℤ) : ℝ)) = 1
    simp
  map_mul' d e := by
    apply Subtype.ext
    change Matrix.diagonal (fun i ↦ ((↑(d.val i * e.val i) : ℤ) : ℝ)) =
      Matrix.diagonal (fun i ↦ ((d.val i : ℤ) : ℝ)) *
        Matrix.diagonal (fun i ↦ ((e.val i : ℤ) : ℝ))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp

/-- The diagonal sign image is the centralizer in the special orthogonal
group of the positive determinant-one diagonal matrices.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
theorem mem_diagonalSignsToSpecialOrthogonal_range_iff (g : K) :
    g ∈ (diagonalSignsToSpecialOrthogonal (ι := ι)).range ↔
      ∀ a : ι → ℝ, (∀ i, 0 < a i) → (∏ i, a i) = 1 →
        Commute g.val (Matrix.diagonal a) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ((specialOrthogonal_commute_positive_diagonal_iff _).mpr
      ⟨d.val, d.property, rfl⟩).2
  · intro h
    obtain ⟨d, hd, he⟩ := (specialOrthogonal_commute_positive_diagonal_iff g.val).mp
      ⟨g.property, h⟩
    exact ⟨⟨d, hd⟩, Subtype.ext he.symm⟩

/-- The exterior power of a complex matrix representation.

Blueprint: unitary_shimura.exterior_tensor_smooth
-/
def matrixExteriorPowerRepresentation {Γ : Type*} [Group Γ]
    (r : Γ →* Matrix ι ι ℂ) (j : ℕ) :
    Representation ℂ Γ W[j] where
  toFun g := exteriorPower.map j (r g).toLin'
  map_one' := by rw [map_one, Matrix.toLin'_one, exteriorPower.map_id]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul, exteriorPower.map_comp]; rfl

/-- The exterior power of the complex coordinate representation of the
real special orthogonal group.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def compactExteriorPowerRepresentation (j : ℕ) : Representation ℂ K W[j] :=
  let C : Matrix ι ι ℝ →+* Matrix ι ι ℂ := (algebraMap ℝ ℂ).mapMatrix
  matrixExteriorPowerRepresentation
    (C.toMonoidHom.comp (Matrix.specialOrthogonalGroup ι ℝ).subtype) j

/-- The tensor square of the compact exterior-power representation.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def compactExteriorTensorRepresentation (j : ℕ) : Representation ℂ K V[j] :=
  (compactExteriorPowerRepresentation j).tprod (compactExteriorPowerRepresentation j)

/-- The restriction of the compact exterior tensor action to the
determinant-one diagonal signs.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def compactExteriorTensorSignRepresentation (j : ℕ) : Representation ℂ D V[j] :=
  (compactExteriorTensorRepresentation j).comp diagonalSignsToSpecialOrthogonal

/-- The linear span of the special orthogonal orbit of a tensor.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def compactExteriorTensorOrbitSpan (j : ℕ) (x : V[j]) :
    Subrepresentation (compactExteriorTensorRepresentation (ι := ι) j) where
  toSubmodule := Submodule.span ℂ (Set.range fun g : K ↦ compactExteriorTensorRepresentation j g x)
  apply_mem_toSubmodule := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      refine Submodule.subset_span ⟨g * h, ?_⟩
      change compactExteriorTensorRepresentation j (g * h) x =
        compactExteriorTensorRepresentation j g (compactExteriorTensorRepresentation j h x)
      rw [map_mul, Module.End.mul_apply]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu

variable [LinearOrder ι] {j : ℕ}

local notation "b[" j "]" => Basis.tensorProduct
  (Basis.exteriorPower j (Pi.basisFun ℂ ι)) (Basis.exteriorPower j (Pi.basisFun ℂ ι))

/-- In the actual compact representation, the sign-fixed tensors are
precisely those supported on equal or complementary subset indices.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
theorem mem_compactExteriorTensorSign_invariants_iff (x : V[j]) :
    x ∈ (compactExteriorTensorSignRepresentation (ι := ι) j).invariants ↔
      ∀ p : powersetCard ι j × powersetCard ι j, b[j].repr x p ≠ 0 →
        p.1.val = p.2.val ∨ p.2.val = p.1.valᶜ := by
  rw [Representation.mem_invariants, ← exteriorTensor_fixed_compact_centralizer_iff j x]
  constructor
  · intro h g hg hcomm
    let gK : K := ⟨g, hg⟩
    obtain ⟨d, hd⟩ := (mem_diagonalSignsToSpecialOrthogonal_range_iff gK).mpr hcomm
    have he := h d
    change compactExteriorTensorRepresentation j (diagonalSignsToSpecialOrthogonal d) x = x at he
    rw [hd] at he
    exact he
  · intro h d
    let g := diagonalSignsToSpecialOrthogonal d
    have hg := (mem_diagonalSignsToSpecialOrthogonal_range_iff g).mp ⟨d, rfl⟩
    exact h g.val g.property hg

/-- Outside middle degree, the diagonal coordinates determine every
tensor fixed by the compact diagonal sign subgroup.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
theorem exteriorTensorDiagonal_injOn_sign_invariants (h : Fintype.card ι ≠ 2 * j) :
    Set.InjOn (exteriorTensorDiagonal (ι := ι) j)
      (Representation.invariants (k := ℂ) (G := D) (V := V[j])
        (compactExteriorTensorSignRepresentation j)) := by
  intro x hx y hy he
  apply b[j].repr.injective
  ext p
  obtain ⟨S, T⟩ := p
  by_cases hST : S = T
  · subst T
    exact congrFun he S
  · have hzero (z : V[j])
        (hz : z ∈ (compactExteriorTensorSignRepresentation (ι := ι) j).invariants) :
        b[j].repr z (S, T) = 0 := by
      by_contra hn
      rcases (mem_compactExteriorTensorSign_invariants_iff z).mp hz (S, T) hn with ht | ht
      · exact hST (Subtype.ext ht)
      · exact h (card_eq_two_mul_of_exteriorTensor_complement S T ht)
    rw [hzero x hx, hzero y hy]

/-- For ordered disjoint pairs, take the wedge of the coordinate vectors
with coefficient one at the first entry of each pair and the prescribed
coefficient at its second entry.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
def coordinatePairWedge (p : Fin j × Bool ↪ ι) (c : Fin j → ℂ) : W[j] :=
  exteriorPower.ιMulti ℂ j (fun i ↦
    Pi.basisFun ℂ ι (p (i, false)) + c i • Pi.basisFun ℂ ι (p (i, true)))

private def complexSign (d : ℤˣ) : ℂ := ((d : ℤ) : ℂ)

private theorem complexSign_sq (d : ℤˣ) : complexSign d * complexSign d = 1 := by
  rcases Int.units_eq_one_or d with rfl | rfl <;> norm_num [complexSign]

omit [LinearOrder ι] in
private theorem compactMatrix_basis_of_signedPermutation (g : Matrix ι ι ℝ)
    (σ : Equiv.Perm ι) (d : ι → ℤˣ)
    (hg : ∀ i l, g i l = if i = σ l then ((d l : ℤ) : ℝ) else 0) (i : ι) :
    (g.map (algebraMap ℝ ℂ)).toLin' (Pi.basisFun ℂ ι i) =
      complexSign (d i) • Pi.basisFun ℂ ι (σ i) := by
  ext l
  rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply, hg, Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply]
  by_cases h : l = σ i <;> simp [h, complexSign]

private theorem exteriorTensorDiagonal_compact_signedPermutation
    (p₀ p : Fin j × Bool ↪ ι) (c₀ : Fin j → ℂ) (hc₀ : ∀ i, c₀ i * c₀ i = -1)
    (g : K) (σ : Equiv.Perm ι) (d : ι → ℤˣ)
    (hσ : ∀ i, σ (p₀ i) = p i)
    (hg : ∀ i l, g.val i l = if i = σ l then ((d l : ℤ) : ℝ) else 0) :
    exteriorTensorDiagonal j
      (compactExteriorTensorRepresentation j g
        (coordinatePairWedge p₀ c₀ ⊗ₜ[ℂ] coordinatePairWedge p₀ c₀)) =
      twoRowPolytabloid p := by
  let s (i : Fin j) := complexSign (d (p₀ (i, false)))
  let t (i : Fin j) := complexSign (d (p₀ (i, true)))
  let c (i : Fin j) := c₀ i * t i * s i
  have hs (i : Fin j) : s i * s i = 1 := complexSign_sq _
  have ht (i : Fin j) : t i * t i = 1 := complexSign_sq _
  have hc (i : Fin j) : c i * c i = -1 := by
    dsimp only [c]
    rw [mul_mul_mul_comm, hs, mul_one, mul_mul_mul_comm, hc₀, ht, mul_one]
  let u : ℂ := ∏ i, s i
  have hu : u * u = 1 := by
    dsimp only [u]
    rw [← Finset.prod_mul_distrib]
    simp [hs]
  have he : compactExteriorPowerRepresentation j g (coordinatePairWedge p₀ c₀) =
      u • coordinatePairWedge p c := by
    let A := (g.val.map (algebraMap ℝ ℂ)).toLin'
    change exteriorPower.map j A (coordinatePairWedge p₀ c₀) = _
    rw [coordinatePairWedge, exteriorPower.map_apply_ιMulti]
    have hb (i : Fin j) :
        A (Pi.basisFun ℂ ι (p₀ (i, false)) +
          c₀ i • Pi.basisFun ℂ ι (p₀ (i, true))) =
          s i • (Pi.basisFun ℂ ι (p (i, false)) + c i • Pi.basisFun ℂ ι (p (i, true))) := by
      simp only [map_add, map_smul, A, compactMatrix_basis_of_signedPermutation _ σ d hg,
        hσ, smul_add, smul_smul]
      have hsc : s i * c i = c₀ i * t i := by
        calc
          s i * c i = (s i * s i) * (c₀ i * t i) := by dsimp only [c]; ring
          _ = _ := by rw [hs, one_mul]
      rw [hsc]
    change exteriorPower.ιMulti ℂ j (fun i ↦
      A (Pi.basisFun ℂ ι (p₀ (i, false)) +
        c₀ i • Pi.basisFun ℂ ι (p₀ (i, true)))) = _
    simp_rw [hb]
    rw [AlternatingMap.map_smul_univ]
    rfl
  unfold compactExteriorTensorRepresentation
  rw [Representation.tprod_apply, TensorProduct.map_tmul, he,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, hu, one_smul]
  exact exteriorTensorDiagonal_isotropicWedgeSquare p c hc

set_option maxHeartbeats 1000000 in
/-- For either choice of imaginary coefficient in every pair, the diagonal
image of the sign-invariant part of the compact orbit span contains the
two-row Specht submodule.

Blueprint: unitary_shimura.exterior_tensor_compact_orbit
-/
theorem subsetDeletion_ker_le_diagonal_compactExteriorTensorOrbitInvariants
    (k : ℕ) (p₀ : Fin (k + 1) × Bool ↪ ι) (c₀ : Fin (k + 1) → ℂ)
    (hc₀ : ∀ i, c₀ i * c₀ i = -1) (hcard : 2 * (k + 1) ≤ Fintype.card ι) :
    let x := coordinatePairWedge p₀ c₀ ⊗ₜ[ℂ] coordinatePairWedge p₀ c₀
    LinearMap.ker (subsetDeletion k) ≤ Submodule.map (exteriorTensorDiagonal (k + 1))
      ((compactExteriorTensorOrbitSpan (k + 1) x).toSubmodule ⊓
        Representation.invariants (k := ℂ) (G := D) (V := V[k + 1])
          (compactExteriorTensorSignRepresentation (k + 1))) := by
  classical
  let _ : Nonempty ι := ⟨p₀ (0, false)⟩
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Invertible (Fintype.card D : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card D ≠ 0))
  let x := coordinatePairWedge p₀ c₀ ⊗ₜ[ℂ] coordinatePairWedge p₀ c₀
  let ρ := compactExteriorTensorRepresentation (ι := ι) (k + 1)
  let L := compactExteriorTensorOrbitSpan (k + 1) x
  let τ : Representation ℂ D V[k + 1] :=
    compactExteriorTensorSignRepresentation (k + 1)
  change LinearMap.ker (subsetDeletion k) ≤
    Submodule.map (exteriorTensorDiagonal (k + 1))
      (L.toSubmodule ⊓ Representation.invariants (k := ℂ) (G := D) (V := V[k + 1]) τ)
  rw [← span_twoRowPolytabloids_eq_ker_subsetDeletion hcard]
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p₀ p p₀.injective p.injective
  obtain ⟨g₀, d, hg₀, hg⟩ := exists_specialOrthogonal_signedPermutation σ
  let g : K := ⟨g₀, hg₀⟩
  let t := ρ g x
  have ht : t ∈ L.toSubmodule := Submodule.subset_span ⟨g, rfl⟩
  let y := τ.averageMap t
  have hyavg : y = ⅟(Fintype.card D : ℂ) • ∑ δ : D, τ δ t := by
    simp [y, Representation.averageMap, GroupAlgebra.average, map_sum,
      LinearMap.sum_apply, LinearMap.smul_apply]
  have hyL : y ∈ L.toSubmodule := by
    rw [hyavg]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro δ _
    exact L.apply_mem_toSubmodule (diagonalSignsToSpecialOrthogonal δ) ht
  have hdiag (δ : D) : exteriorTensorDiagonal (k + 1) (τ δ t) = twoRowPolytabloid p := by
    change exteriorTensorDiagonal (k + 1)
      (ρ (diagonalSignsToSpecialOrthogonal δ) (ρ g x)) = _
    rw [← Module.End.mul_apply, ← map_mul]
    apply exteriorTensorDiagonal_compact_signedPermutation p₀ p c₀ hc₀
      (diagonalSignsToSpecialOrthogonal δ * g) σ (fun l ↦ δ.val (σ l) * d l) hσ
    intro i l
    change (Matrix.diagonal (fun i ↦ ((δ.val i : ℤ) : ℝ)) * g₀) i l =
      if i = σ l then ((↑(δ.val (σ l) * d l) : ℤ) : ℝ) else 0
    rw [Matrix.diagonal_mul, hg]
    by_cases h : i = σ l <;> simp [h]
  refine ⟨y, ⟨hyL, τ.averageMap_invariant t⟩, ?_⟩
  rw [hyavg, map_smul, map_sum]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, invOf_mul_self, one_smul]

end Langlands.RealCoveringGroups
