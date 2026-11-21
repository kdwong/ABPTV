import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordExteriorMonomials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPlaneSubgroups
import Mathlib.Data.Nat.Choose.Basic

/-! # Extending the genuine Cartan action to the even Clifford algebra -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module RealCoveringGroup
open scoped BigOperators

namespace Langlands.RealCoveringGroups

section Extension

variable {Γ I A B : Type*} [Group Γ] [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
  (b : Basis I ℝ A) (f : Γ →* A) (ρ : Γ →* B) (z : Γ)
  (hF : f z = -1) (hρ : ρ z = -1) (u : I → Γ)
  (hu : ∀ i, f (u i) = b i)
  (hΓ : ∀ g, ∃ i, g = u i ∨ g = z * u i)

private def spinCartanLinearExtension : A →ₗ[ℝ] B := b.constr ℝ (fun i ↦ ρ (u i))

include hF hρ hu hΓ in
private theorem spinCartanLinearExtension_apply_group (g : Γ) :
    spinCartanLinearExtension b ρ u (f g) = ρ g := by
  obtain ⟨i, rfl | rfl⟩ := hΓ g
  · rw [hu, spinCartanLinearExtension, Basis.constr_basis]
  · rw [map_mul f, map_mul ρ, hF, hρ, hu, neg_one_mul, neg_one_mul, map_neg,
      spinCartanLinearExtension, Basis.constr_basis]

include hF hρ hu hΓ in
/-- Let the image of a group in a real algebra consist of the signed elements
of a basis. A representation on which the central scalar acts by minus one
has a unique extension to a representation of the algebra. -/
theorem existsUnique_spinCartanAlgebraExtension :
    ∃! F : A →ₐ[ℝ] B, ∀ g, F (f g) = ρ g := by
  let l := spinCartanLinearExtension b ρ u
  have hl : ∀ g, l (f g) = ρ g :=
    spinCartanLinearExtension_apply_group b f ρ z hF hρ u hu hΓ
  have h₁ : l 1 = 1 := by simpa only [map_one] using hl 1
  have hm (x y : A) : l (x * y) = l x * l y := by
    have hx (i : I) (y : A) : l (b i * y) = l (b i) * l y := by
      have h : l.comp (LinearMap.mulLeft ℝ (b i)) =
          (LinearMap.mulLeft ℝ (l (b i))).comp l := by
        apply b.ext
        intro j
        change l (b i * b j) = l (b i) * l (b j)
        rw [← hu i, ← hu j, ← map_mul, hl, hl, hl, map_mul]
      exact LinearMap.congr_fun h y
    have h : l.comp (LinearMap.mulRight ℝ y) = (LinearMap.mulRight ℝ (l y)).comp l := by
      apply b.ext
      intro i
      exact hx i y
    exact LinearMap.congr_fun h x
  let F : A →ₐ[ℝ] B :=
    { toFun := l
      map_one' := h₁
      map_zero' := l.map_zero
      map_add' := l.map_add
      map_mul' := hm
      commutes' := fun t ↦ by
        change l (algebraMap ℝ A t) = algebraMap ℝ B t
        calc
          _ = l (t • (1 : A)) := by rw [Algebra.algebraMap_eq_smul_one]
          _ = _ := by rw [map_smul, h₁, Algebra.algebraMap_eq_smul_one] }
  refine ⟨F, hl, fun G hG ↦ ?_⟩
  have he : G.toLinearMap = F.toLinearMap := by
    apply b.ext
    intro i
    change G (b i) = F (b i)
    rw [← hu i]
    exact (hG (u i)).trans (hl (u i)).symm
  exact AlgHom.ext (fun a ↦ LinearMap.congr_fun he a)

end Extension

section CoordinateCartan

variable {J L : Type*} [Fintype J] [LinearOrder J] [Group L]

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "D" => MonoidHom.range (diagonalSignsToSpecialOrthogonal (ι := J))
local notation "b" => Pi.basisFun ℝ J

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)

theorem typeDCliffordCoordinate_sq (i : J) : Q (b i) = s := by
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.basisFun_apply, Pi.single_apply,
    apply_ite, smul_eq_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem typeDCliffordCoordinate_ortho (i j : J) (h : i ≠ j) : (Q).IsOrtho (b i) (b j) := by
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply,
    polar_weightedSumSquares_real]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t = i
  · subst t
    simp [Pi.basisFun_apply, h]
  · simp [Pi.basisFun_apply, Pi.single_apply, ht]

local notation "B" => cliffordOrderedBasis Q b

private def orderedCoordinateList (A : Finset J) : List J :=
  List.ofFn fun i : Fin A.card ↦ (Set.powersetCard.orderIsoOfFin
    (Set.powersetCard.ofCard (s := A) rfl) i : J)

omit [Fintype J] in
private theorem mem_orderedCoordinateList (A : Finset J) (j : J) :
    j ∈ orderedCoordinateList A ↔ j ∈ A := by
  let e := Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := A) rfl)
  change j ∈ List.ofFn (fun i ↦ (e i : J)) ↔ _
  rw [List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property,
    fun hj ↦ ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

omit [Fintype J] in
private theorem orderedCoordinateList_nodup (A : Finset J) : (orderedCoordinateList A).Nodup := by
  rw [orderedCoordinateList, List.nodup_ofFn]
  intro i j hij
  exact (Set.powersetCard.orderIsoOfFin _).injective (Subtype.ext hij)

local notation "u" => fun j : J ↦ CliffordAlgebra.ι Q (b j)

private theorem cliffordCoordinateWord_commute (j : J) (l : List J) (hl : l.Nodup) :
    (l.map u).prod * u j =
      (((-1 : ℝ) ^ l.length) * (if j ∈ l then -1 else 1)) •
        (u j * (l.map u).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have htail := ih hl.2
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [mul_assoc, htail, mul_smul_comm, ← mul_assoc]
    by_cases hij : i = j
    · subst i
      simp only [hl.1, if_false, List.mem_cons, true_or, if_true,
        mul_neg, neg_neg, mul_one, mul_assoc]
    · have hcomm := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
        (typeDCliffordCoordinate_ortho s i j hij)
      rw [hcomm, neg_mul, smul_neg, ← neg_smul, mul_assoc]
      have hmem : j ∈ i :: l ↔ j ∈ l := by simp [Ne.symm hij]
      rw [if_congr hmem rfl rfl]
      congr 1
      ring

theorem cliffordOrderedBasis_commute_coordinate (A : Finset J) (j : J) :
    B A * u j = (((-1 : ℝ) ^ A.card) * (if j ∈ A then -1 else 1)) • (u j * B A) := by
  have h := cliffordCoordinateWord_commute s j (orderedCoordinateList A) (orderedCoordinateList_nodup A)
  simp only [mem_orderedCoordinateList] at h
  simp only [orderedCoordinateList, List.length_ofFn,
    List.map_ofFn, Function.comp_def] at h
  rw [cliffordOrderedBasis_apply Q b (typeDCliffordCoordinate_ortho s)]
  exact h

private theorem cliffordCoordinateWord_sq (l : List J) (hl : l.Nodup) :
    (l.map u).prod * (l.map u).prod =
      (((-1 : ℝ) ^ l.length.choose 2) * s ^ l.length) • (1 : CliffordAlgebra Q) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hc := cliffordCoordinateWord_commute s i l hl.2
    simp only [hl.1, if_false, mul_one] at hc
    have hsq : u i * u i = s • (1 : CliffordAlgebra Q) := by
      rw [CliffordAlgebra.ι_sq_scalar, typeDCliffordCoordinate_sq, Algebra.algebraMap_eq_smul_one]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ = u i * ((l.map u).prod * u i) * (l.map u).prod := by simp only [mul_assoc]
      _ = (-1 : ℝ) ^ l.length • ((u i * u i) * ((l.map u).prod * (l.map u).prod)) := by
        rw [hc, mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc]
      _ = _ := by
        rw [hsq, ih hl.2, smul_mul_smul_comm, one_mul, smul_smul,
          Nat.choose_succ_succ', Nat.choose_one_right, pow_add, pow_succ]
        congr 1
        ring

/-- The square of an increasing degree-$k$ coordinate product is
the scalar $(-1)^{\binom{k}{2}}s^k$. -/
theorem spinCoordinateWord_sq (A : Finset J) :
    B A * B A = (((-1 : ℝ) ^ A.card.choose 2) * s ^ A.card) • (1 : CliffordAlgebra Q) := by
  rw [cliffordOrderedBasis_apply Q b (typeDCliffordCoordinate_ortho s)]
  simpa only [orderedCoordinateList, List.length_ofFn, List.map_ofFn, Function.comp_def] using
    cliffordCoordinateWord_sq s (orderedCoordinateList A) (orderedCoordinateList_nodup A)

private def coordinateSpinWord (hs : s = 1 ∨ s = -1)
    (A : {A : Finset J // Even A.card}) : spinGroup Q :=
  ⟨B A.val, by
    rw [cliffordOrderedBasis_apply Q b (typeDCliffordCoordinate_ortho s)]
    let l := (orderedCoordinateList A.val).map b
    change (List.ofFn fun i : Fin A.val.card ↦ u
      (Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := A.val) rfl) i)).prod ∈ _
    have he : Even l.length := by simpa [l, orderedCoordinateList] using A.property
    have hm : l.map Q = List.replicate l.length s := by
      change ((orderedCoordinateList A.val).map b).map Q = _
      rw [List.map_map]
      simp only [Function.comp_def, typeDCliffordCoordinate_sq, List.map_const', l, List.length_map]
    have hN : (l.map Q).prod = 1 := by
      rw [hm, List.prod_replicate]
      rcases hs with h | h
      · simp [h]
      · exact h ▸ he.neg_one_pow
    have hn (v : J → ℝ) (hv : v ∈ l) : Q v ≠ 0 := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      rw [typeDCliffordCoordinate_sq]
      rcases hs with h | h <;> norm_num [h]
    simpa only [l, orderedCoordinateList, List.map_ofFn, Function.comp_def] using
      vector_product_mem_spinGroup Q l hn he hN⟩

private theorem coordinateSpinWord_action (hs : s = 1 ∨ s = -1)
    (A : {A : Finset J // Even A.card}) (j : J) :
    (spinVectorAction Q (coordinateSpinWord s hs A) : Module.End ℝ (J → ℝ)) (b j) =
      (if j ∈ A.val then (-1 : ℝ) else 1) • b j := by
  let g := coordinateSpinWord s hs A
  have hg : (g : CliffordAlgebra Q) = B A.val := rfl
  have hu := cliffordOrderedBasis_commute_coordinate s A.val j
  rw [A.property.neg_one_pow, one_mul, ← hg] at hu
  apply clifford_ι_injective Q
  rw [ι_spinVectorAction, map_smul, hu, smul_mul_assoc, mul_assoc]
  have hh : (g : CliffordAlgebra Q) * (g⁻¹ : spinGroup Q) = 1 :=
    congrArg Subtype.val (mul_inv_cancel g)
  rw [hh, mul_one]

private theorem coordinateSpinWord_projection
    (cover : AlgebraicDoubleCover SO L) (spinEquiv : L ≃* spinGroup Q)
    (hproj : ∀ g : L, (cover.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (spinEquiv g) : Module.End ℝ (J → ℝ)))
    (hs : s = 1 ∨ s = -1)
    (A : {A : Finset J // Even A.card}) :
    (cover.proj (spinEquiv.symm (coordinateSpinWord s hs A))).val =
      Matrix.diagonal (fun j ↦ if j ∈ A.val then (-1 : ℝ) else 1) := by
  calc
    _ = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q (coordinateSpinWord s hs A) : Module.End ℝ (J → ℝ)) := by
      simpa only [MulEquiv.apply_symm_apply] using hproj (spinEquiv.symm (coordinateSpinWord s hs A))
    _ = _ := by
      apply Matrix.ext
      intro i j
      rw [LinearMap.toMatrixAlgEquiv'_apply, ← Pi.basisFun_apply ℝ J j]
      rw [coordinateSpinWord_action s hs]
      by_cases h : i = j
      · subst j
        simp [Pi.basisFun_apply]
      · simp [Pi.basisFun_apply, h]

private def coordinateCartanWord
    (cover : AlgebraicDoubleCover SO L) (spinEquiv : L ≃* spinGroup Q)
    (hproj : ∀ g : L, (cover.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (spinEquiv g) : Module.End ℝ (J → ℝ)))
    (hs : s = 1 ∨ s = -1) (A : {A : Finset J // Even A.card}) : cover.preimage D := by
  let a := spinEquiv.symm (coordinateSpinWord s hs A)
  refine ⟨a, (mem_diagonalSignsToSpecialOrthogonal_range_iff (cover.proj a)).mpr ?_⟩
  intro t _ _
  change Commute (cover.proj (spinEquiv.symm (coordinateSpinWord s hs A))).val (Matrix.diagonal t)
  rw [coordinateSpinWord_projection s cover spinEquiv hproj hs]
  let c (j : J) : ℝ := if j ∈ A.val then -1 else 1
  change Matrix.diagonal c * Matrix.diagonal t = Matrix.diagonal t * Matrix.diagonal c
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun j ↦ mul_comm (c j) (t j))

set_option Elab.async false in
private theorem coordinateCartanWord_exhaustive
    (C : AlgebraicDoubleCover SO L) (e : L ≃* spinGroup Q)
    (hp : ∀ g : L, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (e g) : Module.End ℝ (J → ℝ)))
    (hs : s = 1 ∨ s = -1) (g : C.preimage D) :
    ∃ A : {A : Finset J // Even A.card},
      let a : C.preimage D := coordinateCartanWord s C e hp hs A
      g = a ∨ g = (preimageCover C D).z * a := by
  classical
  have hg : C.proj g.val ∈ D := g.property
  obtain ⟨d, hd⟩ := hg
  let A := Finset.univ.filter fun j ↦ d.val j = -1
  have hsign (j : J) : ((d.val j : ℤ) : ℝ) = if j ∈ A then -1 else 1 := by
    rcases Int.units_eq_one_or (d.val j) with H | H <;> simp [A, H]
  have hEven : Even A.card := by
    apply (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).mp
    have hdet : (C.proj g.val).val.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp (C.proj g.val).property).2
    rw [← hd] at hdet
    change (Matrix.diagonal (fun j ↦ ((d.val j : ℤ) : ℝ))).det = 1 at hdet
    rwa [Matrix.det_diagonal, show (fun j ↦ ((d.val j : ℤ) : ℝ)) =
      (fun j ↦ if j ∈ A then -1 else 1) from funext hsign,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hdet
  let I : {A : Finset J // Even A.card} := ⟨A, hEven⟩
  let a : C.preimage D := coordinateCartanWord s C e hp hs I
  have he : C.proj g.val = C.proj a.val := by
    apply Subtype.ext
    change (C.proj g.val).val = (C.proj (e.symm (coordinateSpinWord s hs I))).val
    rw [coordinateSpinWord_projection s C e hp hs, ← hd]
    change Matrix.diagonal (fun j ↦ ((d.val j : ℤ) : ℝ)) = Matrix.diagonal _
    exact congrArg Matrix.diagonal (funext hsign)
  let Cc := preimageCover C D
  have hh : Cc.proj (g * a⁻¹) = 1 := by
    rw [map_mul, map_inv, show Cc.proj g = Cc.proj a from Subtype.ext he, mul_inv_cancel]
  rcases (Cc.kernel_iff _).mp hh with hh | hh
  · exact ⟨I, Or.inl (by simpa [mul_assoc] using congrArg (· * a) hh)⟩
  · exact ⟨I, Or.inr (by simpa [mul_assoc] using congrArg (· * a) hh)⟩

set_option Elab.async false in
/-- The genuine action of the spin Cartan extends uniquely to the even
real Clifford algebra acting by complex-linear endomorphisms. -/
theorem existsUnique_spinCartanCliffordAction
    (C : AlgebraicDoubleCover SO L) (e : L ≃* spinGroup Q)
    (hz : (e C.z : CliffordAlgebra Q) = -1)
    (hp : ∀ g : L, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (e g) : Module.End ℝ (J → ℝ)))
    (hs : s = 1 ∨ s = -1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (δ : Representation ℂ (C.preimage D) V) (hδ : (preimageCover C D).IsGenuine δ) :
    ∃! F : CliffordAlgebra.even Q →ₐ[ℝ] Module.End ℂ V,
      ∀ g : C.preimage D, F ⟨e g.val, spinGroup.mem_even (e g.val).property⟩ = δ g := by
  let f : C.preimage D →* CliffordAlgebra.even Q :=
    { toFun := fun g ↦ ⟨e g.val, spinGroup.mem_even (e g.val).property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h ↦ Subtype.ext (by simp) }
  let B₀ := cliffordOrderedEvenBasis Q b (typeDCliffordCoordinate_ortho s)
  let Cc := preimageCover C D
  have hF : f Cc.z = -1 := Subtype.ext hz
  have hu (A : {A : Finset J // Even A.card}) : f (coordinateCartanWord s C e hp hs A) = B₀ A := by
    apply Subtype.ext
    simp [f, coordinateCartanWord, coordinateSpinWord, B₀]
  have hρ : δ Cc.z = -1 := LinearMap.ext (fun v ↦ by simpa using hδ v)
  exact existsUnique_spinCartanAlgebraExtension B₀ f δ Cc.z hF hρ
    (coordinateCartanWord s C e hp hs) hu (coordinateCartanWord_exhaustive s C e hp hs)

/-- Every ordered monomial of even degree is the image of an element
of the spin Cartan. -/
theorem exists_spinCartan_coordinateEvenBasis_lift
    (C : AlgebraicDoubleCover SO L) (e : L ≃* spinGroup Q)
    (hp : ∀ g : L, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (e g) : Module.End ℝ (J → ℝ)))
    (hs : s = 1 ∨ s = -1) (A : {A : Finset J // Even A.card}) :
    ∃ g : C.preimage D,
      (⟨e g.val, spinGroup.mem_even (e g.val).property⟩ : CliffordAlgebra.even Q) =
        cliffordOrderedEvenBasis Q b (typeDCliffordCoordinate_ortho s) A := by
  refine ⟨coordinateCartanWord s C e hp hs A, Subtype.ext ?_⟩
  simp [coordinateCartanWord, coordinateSpinWord]

end CoordinateCartan

end Langlands.RealCoveringGroups
