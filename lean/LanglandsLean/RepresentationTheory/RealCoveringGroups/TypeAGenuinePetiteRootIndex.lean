import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalOrderedRootBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan

/-! # Ordered matrix planes indexing the roots of the split diagonal Cartan -/

noncomputable section

open Matrix LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [LieRing V] [LieAlgebra ℝ V]

local notation "J" => Fin (n + 1)
local notation "Mat" => Matrix J J ℝ
local notation "sl" => LieAlgebra.SpecialLinear.sl J ℝ
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

variable (D : V ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℝ)
local notation "a" => typeADiagonalCartanIn D

private theorem typeA_pair_unique (i j p q : J) (hij : i ≠ j)
    (h : ∀ X : a, (D X.val : Mat) i i - (D X.val : Mat) j j =
      (D X.val : Mat) p p - (D X.val : Mat) q q) :
    i = p ∧ j = q := by
  have hh := h (typeADiagonalRootDirection D i j)
  rw [typeADiagonalRootDirection_difference D i j hij,
    typeADiagonalRootDirection_matrix] at hh
  simp only [Matrix.diagonal_apply_eq, Pi.sub_apply, Pi.single_apply] at hh
  split_ifs at hh <;> norm_num at hh <;> simp_all

variable [FiniteDimensional ℝ V]

local instance : (typeADiagonalCartanIn D).IsCartanSubalgebra :=
  typeADiagonalCartanIn_isCartan D

local instance : IsTriangularizable ℝ (typeADiagonalCartanIn D) V := by
  letI : IsKilling ℝ sl := isKilling_typeASpecialLinear
  letI : (typeADiagonalLieCartan («J» := J)).IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  letI : IsTriangularizable ℝ (typeADiagonalLieCartan («J» := J)) sl :=
    isTriangularizable_typeADiagonalLieCartan
  exact isTriangularizable_comap_lieEquiv D typeADiagonalLieCartan

/-- The roots of the diagonal Cartan admit oriented plane indices, and
every ordered pair of distinct coordinates occurs. -/
theorem exists_typeA_root_plane_indices :
    ∃ e : (a).root → U,
      (∀ (α : (a).root) (X : a), α.1 X = (D X.val : Mat) (e α (.inl 0)) (e α (.inl 0)) -
        (D X.val : Mat) (e α (.inl 1)) (e α (.inl 1))) ∧
      ∀ i j : J, i ≠ j → ∃ α, e α (.inl 0) = i ∧ e α (.inl 1) = j := by
  classical
  choose p q hpq hα using fun α : (a).root ↦ typeADiagonalCartanIn_root_coordinates D α
  choose e he₀ he₁ using fun α ↦ exists_typeA_planeIndexEquiv (p α) (q α) (hpq α)
  have h₁ (α : (a).root) (X : a) : α.1 X =
      (D X.val : Mat) (e α (.inl 0)) (e α (.inl 0)) -
        (D X.val : Mat) (e α (.inl 1)) (e α (.inl 1)) := by
    rw [he₀, he₁]
    exact hα α X
  refine ⟨e, h₁, fun i j hij ↦ ?_⟩
  obtain ⟨α, h⟩ := exists_typeADiagonalCartanIn_root_of_pair D i j hij
  have he := typeA_pair_unique D i j (e α (.inl 0)) (e α (.inl 1)) hij
    (fun X ↦ (h X).symm.trans (h₁ α X))
  exact ⟨α, he.1.symm, he.2.symm⟩

variable [IsKilling ℝ V]

local notation "Q" => IsKilling.rootSystem a

open RootPairing

/-- The ordered base identifies the type $A$ Weyl group with the
coordinate permutations and identifies all its root reflections. -/
theorem exists_typeA_root_plane_weylEquiv
    (e : (a).root → U)
    (he : ∀ (α : (a).root) (X : a), α.1 X = (D X.val : Mat) (e α (.inl 0)) (e α (.inl 0)) -
      (D X.val : Mat) (e α (.inl 1)) (e α (.inl 1))) :
    ∃ (b : (Q).Base) (s : b.support ≃ Fin n) (u : Equiv.Perm J ≃* (Q).weylGroup),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j)) ∧
      (∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) =
        weylGroup.ofIdx Q i.val) ∧
      ∀ α, u (Equiv.swap (e α (.inl 0)) (e α (.inl 1))) = weylGroup.ofIdx Q α := by
  obtain ⟨b, s, hs, hCartan⟩ := exists_typeADiagonalCartanIn_based_typeA D a (fun _ ↦ Iff.rfl)
  obtain ⟨u, hu⟩ := exists_weylEquiv_typeA Q b s hCartan
  refine ⟨b, s, u, hCartan, hu, fun α ↦ ?_⟩
  exact typeADiagonalCartanIn_weylEquiv_swap D a (fun _ ↦ Iff.rfl) b s hs u hu α
    (e α (.inl 0)) (e α (.inl 1))
    (fun h ↦ (show (0 : Fin 2) ≠ 1 by decide) (Sum.inl.inj ((e α).injective h))) (he α)

/-- The diagonal root coordinates and their Weyl group identification
may be chosen with the same oriented planes. -/
theorem exists_typeA_root_plane_weyl_data :
    ∃ (e : (a).root → U) (b : (Q).Base) (s : b.support ≃ Fin n)
      (u : Equiv.Perm J ≃* (Q).weylGroup),
      (∀ (α : (a).root) (X : a), α.1 X =
        (D X.val : Mat) (e α (.inl 0)) (e α (.inl 0)) -
          (D X.val : Mat) (e α (.inl 1)) (e α (.inl 1))) ∧
      (∀ i j : J, i ≠ j → ∃ α, e α (.inl 0) = i ∧ e α (.inl 1) = j) ∧
      (∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j)) ∧
      (∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) = weylGroup.ofIdx Q i.val) ∧
      ∀ α, u (Equiv.swap (e α (.inl 0)) (e α (.inl 1))) = weylGroup.ofIdx Q α := by
  obtain ⟨e, he, hsurj⟩ := exists_typeA_root_plane_indices D
  obtain ⟨b, s, u, hCartan, hu, hW⟩ := exists_typeA_root_plane_weylEquiv D e he
  exact ⟨e, b, s, u, he, hsurj, hCartan, hu, hW⟩

end Langlands.RealCoveringGroups
