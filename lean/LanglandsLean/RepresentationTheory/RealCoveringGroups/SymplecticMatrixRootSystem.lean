import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCartan
import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeCRootSet
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Roots of the diagonal symplectic Cartan -/

noncomputable section

open Matrix LieAlgebra LieModule Module
open Langlands.RootData

namespace Langlands.RealCoveringGroups

variable {r : ℕ}

local notation "J" => Fin r ⊕ Fin r
local notation "SMat" => Matrix J J ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp (Fin r) ℝ

attribute [local instance] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable (a : LieSubalgebra ℝ L)

private def cartanCoordinates (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hd : ∀ H : L, H ∈ a ↔ (d H : SMat).IsDiag) : a ≃ₗ[ℝ] (Fin r → ℝ) := by
  let f : a →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun H i ↦ (d H : SMat) (.inl i) (.inl i)
      map_add' := fun X Y ↦ by
        funext i
        change (d ((X : L) + (Y : L)) : SMat) (.inl i) (.inl i) = _
        rw [map_add]
        rfl
      map_smul' := fun c X ↦ by
        funext i
        change (d (c • (X : L)) : SMat) (.inl i) (.inl i) = _
        rw [map_smul]
        rfl }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro X Y h
    apply Subtype.ext
    apply d.injective
    apply Subtype.ext
    change (d X : SMat) = (d Y : SMat)
    rw [diagonal_eq_symplecticDiagonalCoordinate (d X) ((hd X).mp X.property),
      diagonal_eq_symplecticDiagonalCoordinate (d Y) ((hd Y).mp Y.property)]
    exact congrArg (fun v ↦ diagonal (symplecticDiagonalCoordinate v)) h
  · intro v
    let Y : 𝔰𝔭 := ⟨diagonal (symplecticDiagonalCoordinate v), diagonal_symplectic_mem v⟩
    refine ⟨⟨d.symm Y, (hd _).mpr ?_⟩, ?_⟩
    · rw [d.apply_symm_apply]
      exact isDiag_diagonal _
    · funext i
      change (d (d.symm Y) : SMat) (.inl i) (.inl i) = v i
      rw [d.apply_symm_apply]
      exact diagonal_apply_eq (symplecticDiagonalCoordinate v) (.inl i)

private def signedBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin r) ℝ V) : J → V
  | .inl i => e i
  | .inr i => -e i

private theorem signedBasis_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin r) ℝ V) : Function.Injective (signedBasis e) := by
  intro p q h
  rcases p with i | i <;> rcases q with j | j
  · exact congrArg Sum.inl (e.injective h)
  · have h' := congrArg (fun v ↦ e.repr v i) h
    change e.repr (e i) i = e.repr (-e j) i at h'
    simp only [map_neg, Finsupp.neg_apply, Basis.repr_self_apply, if_true] at h'
    split at h' <;> norm_num at h'
  · have h' := congrArg (fun v ↦ e.repr v j) h
    change e.repr (-e i) j = e.repr (e j) j at h'
    simp only [map_neg, Finsupp.neg_apply, Basis.repr_self_apply, if_true] at h'
    split at h' <;> norm_num at h'
  · exact congrArg Sum.inr (e.injective (neg_injective h))

private theorem rootSetC_eq_signed_differences {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin r) ℝ V) :
    rootSetC e = {w | ∃ p q : J, p ≠ q ∧ w = signedBasis e p - signedBasis e q} := by
  ext w
  constructor
  · rintro (⟨i, ε, hε, rfl⟩ | ⟨i, j, hij, ε, η, hε, hη, rfl⟩)
    · rcases hε with rfl | rfl
      · exact ⟨.inl i, .inr i, by simp, by simp [signedBasis, two_smul]⟩
      · exact ⟨.inr i, .inl i, by simp, by
          simp [signedBasis, sub_eq_add_neg, two_smul]⟩
    · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
      · exact ⟨.inl i, .inr j, by simp, by simp [signedBasis]⟩
      · exact ⟨.inl i, .inl j, by simpa using hij, by simp [signedBasis, sub_eq_add_neg]⟩
      · exact ⟨.inr i, .inr j, by simpa using hij, by simp [signedBasis]⟩
      · exact ⟨.inr i, .inl j, by simp, by simp [signedBasis, sub_eq_add_neg]⟩
  · rintro ⟨p, q, hpq, rfl⟩
    rcases p with i | i <;> rcases q with j | j
    · exact Or.inr ⟨i, j, fun h ↦ hpq (congrArg Sum.inl h), 1, -1, Or.inl rfl, Or.inr rfl,
        by simp [signedBasis, sub_eq_add_neg]⟩
    · by_cases h : i = j
      · subst j
        exact Or.inl ⟨i, 1, Or.inl rfl, by simp [signedBasis, two_smul]⟩
      · exact Or.inr ⟨i, j, h, 1, 1, Or.inl rfl, Or.inl rfl, by simp [signedBasis]⟩
    · by_cases h : i = j
      · subst j
        exact Or.inl ⟨i, -1, Or.inr rfl, by
          simp [signedBasis, sub_eq_add_neg, two_smul]⟩
      · exact Or.inr ⟨i, j, h, -1, -1, Or.inr rfl, Or.inr rfl,
          by simp [signedBasis, sub_eq_add_neg]⟩
    · exact Or.inr ⟨i, j, fun h ↦ hpq (congrArg Sum.inr h), -1, 1, Or.inr rfl, Or.inl rfl,
        by simp [signedBasis]⟩

variable [FiniteDimensional ℝ L] [a.IsCartanSubalgebra] [IsKilling ℝ L]
  [IsTriangularizable ℝ a L]

set_option maxHeartbeats 1800000 in
/-- The split Cartan identified with diagonal symplectic matrices has the
standard type C roots in the dual basis of the first diagonal block.

Blueprint: unitary_shimura.symplectic_matrix_root_system
-/
theorem exists_rootSetC_of_symplecticLieEquiv (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hd : ∀ H : L, H ∈ a ↔ (d H : SMat).IsDiag) :
    ∃ e : Basis (Fin r) ℝ (Dual ℝ a),
      (∀ (i : Fin r) (H : a), e i H = (d H : SMat) (.inl i) (.inl i)) ∧
      Set.range (IsKilling.rootSystem a).root = rootSetC e := by
  let c := cartanCoordinates a d hd
  let e := ((Pi.basisFun ℝ (Fin r)).map c.symm).dualBasis
  have he (i : Fin r) (H : a) : e i H = c H i := by
    simp [e, Pi.basisFun_repr]
  have hcoord (p : J) (H : a) :
      signedBasis e p H = symplecticDiagonalCoordinate (c H) p := by
    rcases p with i | i <;> simp [signedBasis, symplecticDiagonalCoordinate, he]
  have hdiag (H : a) : (d H : SMat) = diagonal (symplecticDiagonalCoordinate (c H)) :=
    diagonal_eq_symplecticDiagonalCoordinate (d H) ((hd H).mp H.property)
  refine ⟨e, he, ?_⟩
  rw [rootSetC_eq_signed_differences]
  ext w
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨X, hX, hX₀⟩ := α.val.exists_ne_zero
    have hX' : X ∈ weightSpace L (α.val : a → ℝ) :=
      (mem_weightSpace _ _).mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hX)
    obtain ⟨p, q, hpq, hα, _⟩ := exists_smul_symplecticMatrixRootVector_of_mem_rootSpace
      a d (fun H hH ↦ (hd H).mp hH) α hX' hX₀
    refine ⟨p, q, hpq, ?_⟩
    ext H
    simp only [IsKilling.rootSystem_root_apply, Weight.toLinear_apply, LinearMap.sub_apply, hcoord]
    exact hα H
  · rintro ⟨p, q, hpq, rfl⟩
    let χ := signedBasis e p - signedBasis e q
    let E : 𝔰𝔭 := ⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem _ _⟩
    let X := d.symm E
    have hX : X ∈ weightSpace L (χ : a → ℝ) := by
      apply (mem_weightSpace _ _).mpr
      intro H
      apply d.injective
      change d ⁅(H : L), X⁆ = d (χ H • X)
      rw [d.map_lie, map_smul]
      change ⁅d (H : L), d (d.symm E)⁆ = χ H • d (d.symm E)
      rw [d.apply_symm_apply]
      apply Subtype.ext
      change ⁅(d H : SMat), symplecticMatrixRootVector p q⁆ =
        χ H • symplecticMatrixRootVector p q
      rw [hdiag H, lie_symplecticMatrixRootVector]
      simp only [χ, LinearMap.sub_apply, hcoord]
    have hX₀ : X ≠ 0 := by
      intro h
      have hz := congrArg (fun Y : L ↦ (d Y : SMat) p q) h
      change (d (d.symm E) : SMat) p q = (d 0 : SMat) p q at hz
      rw [d.apply_symm_apply, map_zero] at hz
      exact one_ne_zero ((symplecticMatrixRootVector_apply p q).symm.trans hz)
    let α : Weight ℝ a L := ⟨χ, fun h ↦ hX₀ (by
      simpa only [h, LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace L _ hX)⟩
    have hα : α.IsNonZero := by
      intro h
      apply hpq
      apply signedBasis_injective e
      apply sub_eq_zero.mp
      exact LinearMap.ext (fun H ↦ congrFun h H)
    exact ⟨⟨α, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
      true_and] using hα⟩, rfl⟩

/-- A split Cartan identified with diagonal symplectic matrices admits a
base with the standard type C Cartan matrix.

Blueprint: unitary_shimura.symplectic_matrix_root_system
-/
theorem exists_hasCartanType_C_of_symplecticLieEquiv (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hd : ∀ H : L, H ∈ a ↔ (d H : SMat).IsDiag) :
    ∃ b : (IsKilling.rootSystem a).Base,
      TauCeti.HasCartanType (IsKilling.rootSystem a) b (.C r) := by
  obtain ⟨e, _, he⟩ := exists_rootSetC_of_symplecticLieEquiv a d hd
  exact exists_hasCartanType_C_of_rootSetC _ e he

/-- The standard simple roots of the diagonal symplectic Cartan have the
successive difference functionals followed by twice the last coordinate.

Blueprint: unitary_shimura.symplectic_matrix_root_system
-/
theorem exists_based_typeC_coordinates_of_symplecticLieEquiv (d : L ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hd : ∀ H : L, H ∈ a ↔ (d H : SMat).IsDiag) :
    let P := IsKilling.rootSystem a
    IsEmpty P.EmbeddedG2 ∧ ∃ (b : P.Base) (s : b.support ≃ Fin r),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.C r (s i) (s j)) ∧
      ∀ (i : b.support) (H : a),
        i.val.val H =
          if ((s i : Fin r) : ℕ) + 1 < r then
            (d H : SMat) (.inl (s i)) (.inl (s i)) -
              (d H : SMat) (.inl (Order.succ (s i))) (.inl (Order.succ (s i)))
          else (d H : SMat) (.inl (s i)) (.inl (s i)) + (d H : SMat) (.inl (s i)) (.inl (s i)) := by
  obtain ⟨e, he, hroots⟩ := exists_rootSetC_of_symplecticLieEquiv a d hd
  obtain ⟨hG2, b, s, hs, h⟩ := exists_based_hasCartanType_C_of_rootSetC _ e hroots
  refine ⟨hG2, b, s, hs, fun i H ↦ ?_⟩
  have hH := LinearMap.congr_fun (h i) H
  split_ifs at hH ⊢ with hi
  · simpa only [IsKilling.rootSystem_root_apply, Weight.toLinear_apply, LinearMap.sub_apply, he]
      using hH
  · simpa only [IsKilling.rootSystem_root_apply, Weight.toLinear_apply, LinearMap.add_apply, he]
      using hH

end Langlands.RealCoveringGroups
