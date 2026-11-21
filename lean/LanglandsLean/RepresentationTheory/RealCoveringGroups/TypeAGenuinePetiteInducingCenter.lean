import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetitePlaneMatrices
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount

/-! # The central characters of the covered finite Cartan in type A -/

noncomputable section

open Matrix

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {n : ℕ} {L : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L] [ConnectedSpace L]

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "Mat" => Matrix J J ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)))

local notation "M" => C.preimage D
local notation "z" => (preimageCover C D).z
local notation "γ" => typeACoveredCompactPlaneRotation C hp

private theorem constant_projected_diagonal_signs
    (hfull : ∀ e : U, γ e (2 * Real.pi) = C.z) (x : Subgroup.center M) :
    ∀ i j, (C.proj x.val.val).val i i = (C.proj x.val.val).val j j :=
  (typeA_covered_diagonalSigns_center C hp (fun e t ↦ γ e t)
    (fun e ↦ (γ e).continuous) (typeACoveredCompactPlaneRotation_zero C hp)
    (typeACoveredCompactPlaneRotation_add C hp)
    hfull
    (typeACoveredCompactPlaneRotation_proj C hp) x.val).mp x.property

private theorem projected_signs_eq_one_or_neg_one
    (hfull : ∀ e : U, γ e (2 * Real.pi) = C.z) (x : Subgroup.center M) :
    C.proj x.val.val = 1 ∨ (C.proj x.val.val).val = (-1 : Mat) := by
  obtain ⟨d, hd⟩ := x.val.property
  have hconst (i j : J) : d.val i = d.val j := by
    have h := constant_projected_diagonal_signs C hp hfull x i j
    rw [← hd] at h
    change (Matrix.diagonal (fun k ↦ ((d.val k : ℤ) : ℝ))) i i =
      (Matrix.diagonal (fun k ↦ ((d.val k : ℤ) : ℝ))) j j at h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
    exact Units.ext (by exact_mod_cast h)
  let j : J := Fin.last n
  rcases Int.units_eq_one_or (d.val j) with h | h
  · left
    have he : d = 1 := Subtype.ext (funext fun i ↦ (hconst i j).trans h)
    rw [← hd, he, map_one]
  · right
    rw [← hd]
    change Matrix.diagonal (fun i ↦ ((d.val i : ℤ) : ℝ)) = -1
    have hd' : (fun i : J ↦ ((d.val i : ℤ) : ℝ)) = -(fun _ ↦ (1 : ℝ)) := by
      funext i
      rw [(hconst i j).trans h]
      simp
    rw [hd']
    ext i k
    by_cases hik : i = k
    · subst k
      simp
    · simp [Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]

/-- In odd dimension the centre of the covered finite Cartan consists
of the identity and the covering involution. -/
theorem typeA_odd_coveredCartan_center
    (hfull : ∀ e : U, γ e (2 * Real.pi) = C.z) (hn : Odd (n + 1)) (x : Subgroup.center M) :
    x.val = 1 ∨ x.val = z := by
  obtain ⟨d, hd⟩ := x.val.property
  have hc (i j : J) : d.val i = d.val j := by
    have h := constant_projected_diagonal_signs C hp hfull x i j
    rw [← hd] at h
    change (Matrix.diagonal (fun k ↦ ((d.val k : ℤ) : ℝ))) i i =
      (Matrix.diagonal (fun k ↦ ((d.val k : ℤ) : ℝ))) j j at h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
    exact Units.ext (by exact_mod_cast h)
  have he : d = 1 := typeA_eq_one_of_constant_diagonalSigns_odd (by simpa using hn) d hc
  apply ((preimageCover C D).kernel_iff x.val).mp
  apply Subtype.ext
  change C.proj x.val.val = 1
  rw [← hd, he, map_one]

private theorem half_rotation_mem_coveredCartan (e : U) : γ e Real.pi ∈ M := by
  change C.proj (γ e Real.pi) ∈ D
  rw [typeACoveredCompactPlaneRotation_proj C hp e Real.pi]
  exact typeA_planeRotation_half_mem_diagonalSigns e

private theorem sq_list_prod_eq_pow_of_commuting_factors
    {ι G : Type*} [Group G] (a : ι → G) (z₀ : G)
    (hc : ∀ i j, Commute (a i) (a j)) (hs : ∀ i, a i ^ 2 = z₀) (l : List ι) :
    (l.map a).prod ^ 2 = z₀ ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hcomm : Commute (a i) (l.map a).prod := by
      clear ih
      induction l with
      | nil => exact Commute.one_right _
      | cons j l ih' =>
        simp only [List.map_cons, List.prod_cons]
        exact (hc i j).mul_right ih'
    rw [List.map_cons, List.prod_cons, hcomm.mul_pow, hs, ih, List.length_cons, pow_succ']

/-- In even dimension the product of the consecutive half rotations is
central in the covered finite Cartan. Its projection is the negative
identity, and its two lifts give the two additional central elements. -/
theorem typeA_even_coveredCartan_center
    (hfull : ∀ e : U, γ e (2 * Real.pi) = C.z)
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (hn : 2 * ((n + 1) / 2) = n + 1) :
    ∃ c : Subgroup.center M,
      c.val.val = ((Finset.univ : Finset P).toList.map (fun i ↦ γ (e i) Real.pi)).prod ∧
      (C.proj c.val.val).val = (-1 : Mat) ∧
      c.val ^ 2 = z ^ ((n + 1) / 2) ∧
      ∀ x : Subgroup.center M, x.val = 1 ∨ x.val = z ∨ x.val = c.val ∨ x.val = z * c.val := by
  classical
  let l := (Finset.univ : Finset P).toList
  have hP (f : U) (t : ℝ) : C.proj (γ f t) = typeACompactPlaneRotation f t :=
    typeACoveredCompactPlaneRotation_proj C hp f t
  let a (i : P) : M := ⟨γ (e i) Real.pi, half_rotation_mem_coveredCartan C hp (e i)⟩
  let c' := (l.map a).prod
  have hc' : c'.val = (l.map fun i ↦ γ (e i) Real.pi).prod := by
    change (C.preimage D).subtype c' = _
    simp [c', map_list_prod, List.map_map, a, Function.comp_def]
  have hcproj : (C.proj c'.val).val = (-1 : Mat) := by
    rw [hc']
    simp only [map_list_prod, List.map_map, Function.comp_def, hP]
    exact typeA_consecutivePlaneHalfRotations_product_matrix_of_even e he₀ he₁ hn
  have hcZ : c' ∈ Subgroup.center M := by
    apply (typeA_covered_diagonalSigns_center C hp (fun e t ↦ γ e t)
      (fun e ↦ (γ e).continuous) (typeACoveredCompactPlaneRotation_zero C hp)
      (typeACoveredCompactPlaneRotation_add C hp)
      hfull
      (typeACoveredCompactPlaneRotation_proj C hp) c').mpr
    intro i j
    simp [hcproj]
  have hcomm (i j : P) : Commute (a i) (a j) := by
    by_cases hij : i = j
    · subst j
      exact Commute.refl _
    · apply Subtype.ext
      have he := conjugate_lifted_plane_rotation C hp (γ (e j)) (γ (e j)).continuous
        (typeACoveredCompactPlaneRotation_zero C hp (e j)) (γ (e i) Real.pi) true (fun t ↦ by
          simp only [if_true, hP]
          rw [(typeA_consecutivePlaneRotations_commute e he₀ he₁ hij Real.pi t).eq,
            mul_inv_cancel_right])
      exact mul_inv_eq_iff_eq_mul.mp (he Real.pi)
  have hs (i : P) : a i ^ 2 = z := by
    apply Subtype.ext
    change γ (e i) Real.pi ^ 2 = C.z
    rw [pow_two, ← typeACoveredCompactPlaneRotation_add C hp (e i) Real.pi Real.pi, ← two_mul,
      hfull]
  have hc2 : c' ^ 2 = z ^ ((n + 1) / 2) := by
    rw [show c' = (l.map a).prod from rfl, sq_list_prod_eq_pow_of_commuting_factors a z hcomm hs,
      Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨c', hcZ⟩, hc', hcproj, hc2, fun x ↦ ?_⟩
  rcases projected_signs_eq_one_or_neg_one C hp hfull x with h | h
  · have he : (preimageCover C D).proj x.val = 1 := Subtype.ext h
    exact ((preimageCover C D).kernel_iff x.val).mp he |>.elim Or.inl (Or.inr ∘ Or.inl)
  · have he : (C.proj x.val.val) = C.proj c'.val := Subtype.ext (h.trans hcproj.symm)
    rcases typeA_eq_or_eq_z_mul_of_proj_eq C he with hx | hx
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext hx)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext hx)))

end Langlands.RealCoveringGroups
