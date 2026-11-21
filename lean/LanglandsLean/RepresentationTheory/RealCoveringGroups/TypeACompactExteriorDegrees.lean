import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorWeights

/-! # Exterior degrees of spherical type A compact representations

The home node is `unitary_shimura.exterior_tensor_sign_invariants`.
-/

noncomputable section

open Module Set
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

variable {J V : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [AddCommGroup V] [Module ℂ V]

local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => (A ⊓ K)

/-- If a spherical representation of the standard special orthogonal
subgroup embeds into two exterior powers of degrees at most half the
dimension, the two degrees are equal.

Blueprint: unitary_shimura.exterior_tensor_sign_invariants
-/
theorem typeAExteriorDegrees_eq_of_fixed_intertwiner
    (Q : K →* Matrix J J ℂ)
    (hQ : ∀ g : K, Q g = g.val.val.map (algebraMap ℝ ℂ))
    (ρ : Representation ℂ K V) (r s : ℕ)
    (hr : 2 * r ≤ Fintype.card J) (hs : 2 * s ≤ Fintype.card J)
    (f : ρ.IntertwiningMap (matrixExteriorTensorOfDegrees Q Q r s))
    (hf : Function.Injective f) (v : V) (hv : v ≠ 0)
    (hfix : ∀ m : ↥M, ρ (Subgroup.inclusion (inf_le_right : M ≤ K) m) v = v) :
    r = s := by
  apply exteriorTensor_degrees_eq_of_nonzero_diagonal_sign_fixed r s hr hs (f v)
    (fun h ↦ hv (hf (h.trans (map_zero f).symm)))
  intro a ha
  let d := diagonalSignsToSpecialOrthogonal (ι := J) ⟨a, ha⟩
  let e := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  let g := e d
  have hmem : g.val ∈ A := ⟨fun j ↦ ((a j : ℤ) : ℝ), rfl⟩
  let m : ↥M := ⟨g.val, hmem, g.property⟩
  have hm : ρ g v = v := hfix m
  have he := (f.isIntertwining ρ (matrixExteriorTensorOfDegrees Q Q r s) g v).symm
  rw [hm] at he
  have hdiag : Q g = Matrix.diagonal (fun j ↦ ((a j : ℤ) : ℂ)) := by
    rw [hQ]
    change (Matrix.diagonal (fun j ↦ ((a j : ℤ) : ℝ))).map (algebraMap ℝ ℂ) = _
    rw [Matrix.diagonal_map (map_zero _)]
    exact congrArg Matrix.diagonal (funext fun j ↦ Complex.ofReal_intCast (a j : ℤ))
  change TensorProduct.map (exteriorPower.map r (Q g).toLin')
    (exteriorPower.map s (Q g).toLin') (f v) = f v at he
  rwa [hdiag] at he

section Wedges

variable {ι : Type*} [Fintype ι]

/-- In the equal-degree orthogonal realization, the two basis wedges
in the highest-weight tensor coincide and each is a product of isotropic
vectors on the disjoint planes in the support of the weight.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_coordinatePairWedge_of_equal_exterior_degrees_with_support
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j)
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = q i) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (q i)))
    (m : ι → ℤ) (hm : ∀ i, |m i| ≤ 2) (k : ℕ)
    (hr : k = (Finset.univ.filter fun i ↦ m i ≠ 0).card)
    (hs : k = (Finset.univ.filter fun i ↦ |m i| = 2).card)
    (S T : powersetCard J k)
    (hST : ∀ i, orthogonalExteriorPairWeight p q S.val T.val i = m i) :
    ∃ (e : Fin k × Bool ↪ J) (a : ℂ) (c : Fin k → ℂ) (j : Fin k → ι),
      (∀ i, c i * c i = -1) ∧
      (∀ i, m (j i) ≠ 0 ∧ e (i, false) = p (j i) ∧ e (i, true) = q (j i)) ∧
      (Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)) (S, T) =
        (a * a) • (coordinatePairWedge e c ⊗ₜ[ℂ] coordinatePairWedge e c) := by
  classical
  let P := Finset.univ.filter fun i ↦ |m i| = 2
  let C := Finset.univ.filter fun i ↦ m i ≠ 0
  have hAC : P = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hz ↦ by simp [hz] at h⟩
    · exact (hr.symm.trans hs).le
  have hm' (i : ι) : m i = 0 ∨ m i = 2 ∨ m i = -2 := by
    by_cases h : m i = 0
    · exact Or.inl h
    · have hi : i ∈ P := hAC ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩ : i ∈ C)
      have he := (Finset.mem_filter.mp hi).2
      right
      by_cases hn : 0 ≤ m i
      · exact Or.inl ((abs_of_nonneg hn).symm.trans he)
      · rw [abs_of_neg (lt_of_not_ge hn)] at he
        exact Or.inr (by omega)
  let u (i : ι) := if m i < 0 then q i else p i
  have hu : Function.Injective u := by
    intro i j h
    dsimp only [u] at h
    split_ifs at h
    · exact hq h
    · exact (hpq j i h.symm).elim
    · exact (hpq i j h).elim
    · exact hp h
  let Z := C.image u
  have hpZ (i : ι) : p i ∈ Z ↔ 0 < m i := by
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have hj₀ := (Finset.mem_filter.mp hj).2
      dsimp only [u] at he
      split_ifs at he with hn
      · exact (hpq i j he.symm).elim
      · exact hp he ▸ (by omega : 0 < m j)
    · intro hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩,
        if_neg (by omega)⟩
  have hqZ (i : ι) : q i ∈ Z ↔ m i < 0 := by
    constructor
    · intro hi
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp hi
      dsimp only [u] at he
      split_ifs at he with hn
      · exact hq he ▸ hn
      · exact (hpq j i he).elim
    · intro hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩,
        if_pos hi⟩
  have hcZ : Z.card = k := (Finset.card_image_of_injective C hu).trans hr.symm
  have hZZ (i : ι) : orthogonalExteriorPairWeight p q Z Z i = m i := by
    unfold orthogonalExteriorPairWeight
    rcases hm' i with hi | hi | hi <;> simp [hpZ, hqZ, hi]
  obtain ⟨ST, _, huniq⟩ := existsUnique_orthogonalExteriorPairWeight_signed p q hp hq hpq m hm
  have h1 := huniq (S.val, T.val) ⟨(powersetCard.card_eq S).trans hr,
    (powersetCard.card_eq T).trans hs, hST⟩
  have h2 := huniq (Z, Z) ⟨hcZ.trans hr, hcZ.trans hs, hZZ⟩
  have he := h1.trans h2.symm
  have hS : S.val = Z := congrArg Prod.fst he
  have hT : T = S := Subtype.ext ((congrArg Prod.snd he).trans hS.symm)
  subst T
  let f := powersetCard.ofFinEmbEquiv.symm S
  have hf (a : Fin k) : f a ∈ Z := hS ▸ (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp
    ⟨a, rfl⟩
  choose j hjmem hj using fun a ↦ Finset.mem_image.mp (hf a)
  have hjinj : Function.Injective j := by
    intro a a' he
    apply f.injective
    exact (hj a).symm.trans ((congrArg u he).trans (hj a'))
  let e : Fin k × Bool ↪ J :=
    ⟨fun z ↦ if z.2 then q (j z.1) else p (j z.1), by
      rintro ⟨a, x⟩ ⟨a', y⟩
      cases x <;> cases y <;> simp only [Bool.false_eq_true, if_false, if_true]
      · exact fun h ↦ Prod.ext (hjinj (hp h)) rfl
      · exact fun h ↦ (hpq _ _ h).elim
      · exact fun h ↦ (hpq _ _ h.symm).elim
      · exact fun h ↦ Prod.ext (hjinj (hq h)) rfl⟩
  have hpair (a : Fin k) : f a = p (j a) ∨ f a = q (j a) := by
    rw [← hj a]
    unfold u
    split_ifs <;> simp
  choose a c hc hval using fun i ↦ hb (j i) (f i) (hpair i)
  refine ⟨e, ∏ i, a i, c, j, hc, fun i ↦ ⟨(Finset.mem_filter.mp (hjmem i)).2, rfl, rfl⟩, ?_⟩
  have hw : (b.exteriorPower k) S = (∏ i, a i) • coordinatePairWedge e c := by
    rw [exteriorPower.basis_apply]
    change exteriorPower.ιMulti ℂ k (fun i ↦ b (f i)) = _
    simp_rw [hval]
    rw [AlternatingMap.map_smul_univ]
    rfl
  rw [Basis.tensorProduct_apply', hw, TensorProduct.smul_tmul_smul]

/-- In the equal-degree orthogonal realization, the two basis wedges
in the highest-weight tensor coincide and each is a product of isotropic
vectors supported on disjoint coordinate planes.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_coordinatePairWedge_of_equal_exterior_degrees
    (p q : ι → J) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j)
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = q i) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (q i)))
    (m : ι → ℤ) (hm : ∀ i, |m i| ≤ 2) (k : ℕ)
    (hr : k = (Finset.univ.filter fun i ↦ m i ≠ 0).card)
    (hs : k = (Finset.univ.filter fun i ↦ |m i| = 2).card)
    (S T : powersetCard J k)
    (hST : ∀ i, orthogonalExteriorPairWeight p q S.val T.val i = m i) :
    ∃ (e : Fin k × Bool ↪ J) (a : ℂ) (c : Fin k → ℂ),
      (∀ i, c i * c i = -1) ∧
      (Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)) (S, T) =
        (a * a) • (coordinatePairWedge e c ⊗ₜ[ℂ] coordinatePairWedge e c) := by
  obtain ⟨e, a, c, _, hc, _, hv⟩ :=
    exists_coordinatePairWedge_of_equal_exterior_degrees_with_support
      p q hp hq hpq b hb m hm k hr hs S T hST
  exact ⟨e, a, c, hc, hv⟩

end Wedges

end Langlands.RealCoveringGroups
