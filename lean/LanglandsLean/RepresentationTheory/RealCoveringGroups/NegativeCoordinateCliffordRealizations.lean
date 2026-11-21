import LanglandsLean.RepresentationTheory.RealCoveringGroups.PairedNegativeClifford

/-! Endomorphism realizations for negative coordinate Clifford forms of arbitrary finite rank. -/

noncomputable section

open CliffordAlgebra Module
open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

section Isometries

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {Q : QuadraticForm k V} {Q' : QuadraticForm k W}

private theorem cliffordMap_mem_even (f : Q →qᵢ Q') {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) : CliffordAlgebra.map f x ∈ CliffordAlgebra.even Q' := by
  change x ∈ CliffordAlgebra.evenOdd Q 0 at hx
  refine CliffordAlgebra.even_induction Q
    (motive := fun y _ ↦ CliffordAlgebra.map f y ∈ CliffordAlgebra.even Q')
    ?_ ?_ ?_ x hx
  · intro c
    rw [AlgHom.commutes]
    exact (CliffordAlgebra.even Q').algebraMap_mem c
  · intro x y _ _ hx hy
    rw [map_add]
    exact (CliffordAlgebra.even Q').add_mem hx hy
  · intro u v x _ hx
    rw [map_mul, map_mul, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
    exact (CliffordAlgebra.even Q').mul_mem
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q' _ _) hx

/-- An isometry induces an algebra equivalence on the even Clifford subalgebras. -/
def evenCliffordEquivOfIsometry (f : Q.IsometryEquiv Q') :
    CliffordAlgebra.even Q ≃ₐ[k] CliffordAlgebra.even Q' where
  toFun x := ⟨CliffordAlgebra.equivOfIsometry f x.val,
    cliffordMap_mem_even f.toIsometry x.property⟩
  invFun y := ⟨CliffordAlgebra.equivOfIsometry f.symm y.val,
    cliffordMap_mem_even f.symm.toIsometry y.property⟩
  left_inv x := Subtype.ext ((CliffordAlgebra.equivOfIsometry f).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((CliffordAlgebra.equivOfIsometry f).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext ((CliffordAlgebra.equivOfIsometry f).map_mul x.val y.val)
  map_add' x y := Subtype.ext ((CliffordAlgebra.equivOfIsometry f).map_add x.val y.val)
  commutes' c := Subtype.ext ((CliffordAlgebra.equivOfIsometry f).commutes c)

end Isometries

section Coordinates

variable {J K : Type} [Fintype J] [Fintype K]

local notation "Q[" I "]" => QuadraticMap.weightedSumSquares ℂ (fun _ : I ↦ (-1 : ℂ))

/-- Distinct coordinate basis vectors are orthogonal for the negative coordinate form. -/
theorem negativeComplexCoordinate_ortho (i j : J) (hij : i ≠ j) :
    (Q[J]).IsOrtho (Pi.basisFun ℂ J i) (Pi.basisFun ℂ J j) := by
  classical
  apply QuadraticMap.isOrtho_def.mpr
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t = i
  · subst t
    simp [Pi.basisFun_apply, Pi.single_apply, hij, Ne.symm hij]
  · simp [Pi.basisFun_apply, Pi.single_apply, ht]

/-- Each coordinate basis vector has value minus one under the negative coordinate form. -/
theorem negativeComplexCoordinate_sq (i : J) : Q[J] (Pi.basisFun ℂ J i) = -1 := by
  classical
  simp [QuadraticMap.weightedSumSquares_apply, Pi.basisFun_apply, Pi.single_apply]

/-- Relabelling coordinates preserves the negative definite coordinate form. -/
def negativeCoordinateIsometryEquiv (u : J ≃ K) : (Q[J]).IsometryEquiv Q[K] where
  toLinearEquiv := LinearEquiv.funCongrLeft ℂ ℂ u.symm
  map_app' x := by
    dsimp only [LinearEquiv.funCongrLeft, LinearEquiv.ofLinearMap, LinearMap.funLeft]
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Function.comp_apply]
    exact Equiv.sum_comp u.symm (fun j : J ↦ (-1 : ℂ) * (x j * x j))

/-- Separating one coordinate identifies the negative coordinate form
with the augmented form used in the even-Clifford equivalence. -/
def negativeCoordinateAugmentedIsometryEquiv (u : J ≃ K ⊕ Unit) :
    (Q[J]).IsometryEquiv (CliffordAlgebra.EquivEven.Q' Q[K]) := by
  let E : (J → ℂ) ≃ₗ[ℂ] ((K → ℂ) × ℂ) :=
    { toFun := fun x ↦ (fun i ↦ x (u.symm (Sum.inl i)), x (u.symm (Sum.inr ())))
      invFun := fun y j ↦ Sum.elim y.1 (fun _ ↦ y.2) (u j)
      left_inv := fun x ↦ by
        funext j
        rcases h : u j with i | v
        · have hu := u.symm_apply_apply j
          rw [h] at hu
          simpa only [h, Sum.elim_inl] using congrArg x hu
        · cases v
          have hu := u.symm_apply_apply j
          rw [h] at hu
          simpa only [h, Sum.elim_inr] using congrArg x hu
      right_inv := fun y ↦ by
        apply Prod.ext
        · funext i
          simp only [Equiv.apply_symm_apply, Sum.elim_inl]
        · simp only [Equiv.apply_symm_apply, Sum.elim_inr]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨E, fun x ↦ ?_⟩
  have hsum : (∑ j : J, -(x j * x j)) =
      (∑ i : K, -(x (u.symm (Sum.inl i)) * x (u.symm (Sum.inl i)))) +
        -(x (u.symm (Sum.inr ())) * x (u.symm (Sum.inr ()))) := by
    calc
      _ = ∑ t : K ⊕ Unit, -(x (u.symm t) * x (u.symm t)) := by
        exact (Equiv.sum_comp u.symm (fun j : J ↦ -(x j * x j))).symm
      _ = _ := by simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  simpa only [CliffordAlgebra.EquivEven.Q'_apply, QuadraticMap.weightedSumSquares_apply,
    E, smul_eq_mul, neg_one_mul, sub_eq_add_neg, pow_two] using hsum.symm

/-- In even dimension the negative coordinate Clifford algebra is the
full endomorphism algebra of the exterior space in half as many coordinates. -/
def negativeEvenCoordinateCliffordExteriorEquiv [LinearOrder J]
    (he : Even (Fintype.card J)) :
    CliffordAlgebra Q[J] ≃ₐ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ)) := by
  classical
  let I := Fin (Fintype.card J / 2)
  have hcard : Fintype.card J = Fintype.card (I ⊕ I) := by
    obtain ⟨r, hr⟩ := he
    simp only [Fintype.card_sum, Fintype.card_fin, I]
    omega
  let u : J ≃ I ⊕ I := Fintype.equivOfCardEq hcard
  exact (CliffordAlgebra.equivOfIsometry (negativeCoordinateIsometryEquiv u)).trans
    (pairedNegativeCliffordExteriorEquiv I)

/-- In odd dimension the even negative coordinate Clifford algebra is
the full endomorphism algebra of the exterior space in the lower half-rank. -/
def negativeOddCoordinateEvenCliffordExteriorEquiv [LinearOrder J]
    (ho : Odd (Fintype.card J)) :
    CliffordAlgebra.even Q[J] ≃ₐ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ)) := by
  classical
  let I := Fin (Fintype.card J / 2)
  have hcard : Fintype.card J = Fintype.card ((I ⊕ I) ⊕ Unit) := by
    obtain ⟨r, hr⟩ := ho
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, I]
    omega
  let u : J ≃ (I ⊕ I) ⊕ Unit := Fintype.equivOfCardEq hcard
  exact (evenCliffordEquivOfIsometry (negativeCoordinateAugmentedIsometryEquiv u)).trans
    (pairedAugmentedEvenCliffordExteriorEquiv I)

end Coordinates

end Langlands.RealCoveringGroups
