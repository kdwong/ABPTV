import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinGroupTopology
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizedProducts
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SplitUnitQuadrics
import Mathlib.Data.List.Induction
import Mathlib.Topology.Connected.PathConnected

/-! # Path connectedness of the real Spin group from its unit quadrics -/

noncomputable section

open CliffordAlgebra
open scoped Pointwise

namespace Langlands.ClassicalAndExceptionalGroups

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

private def productsOfValues (s : List ℝ) : Set (CliffordAlgebra Q) :=
  {x | ∃ l : List V, l.map Q = s ∧ x = (l.map (ι Q)).prod}

private theorem isPathConnected_productsOfValues_of_quadrics
    [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    [ContinuousAdd (CliffordAlgebra Q)] [ContinuousMul (CliffordAlgebra Q)]
    (s : List ℝ) (hs : ∀ c ∈ s, IsPathConnected {v : V | Q v = c}) :
    IsPathConnected (productsOfValues Q s) := by
  induction s with
  | nil =>
    have he : productsOfValues Q [] = {1} := by
      ext x
      simp [productsOfValues]
    rw [he]
    exact isPathConnected_singleton (1 : CliffordAlgebra Q)
  | cons c s ih =>
    have hquad : IsPathConnected {v : V | Q v = c} := hs c List.mem_cons_self
    have hι : Continuous (ι Q) := IsModuleTopology.continuous_of_linearMap _
    have he : productsOfValues Q (c :: s) = (ι Q '' {v | Q v = c}) * productsOfValues Q s := by
      ext x
      constructor
      · rintro ⟨l, hl, rfl⟩
        cases l with
        | nil => simp at hl
        | cons v l =>
          obtain ⟨hv, hl⟩ := List.cons.inj hl
          exact Set.mul_mem_mul ⟨v, hv, rfl⟩ ⟨l, hl, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
        change Q v = c at hv
        exact ⟨v :: l, by simp [hv, hl], rfl⟩
    rw [he]
    exact (hquad.image hι).mul (ih fun a ha ↦ hs a (List.mem_cons_of_mem _ ha))

private theorem isPathConnected_productsOfValues [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    [ContinuousAdd (CliffordAlgebra Q)] [ContinuousMul (CliffordAlgebra Q)]
    (hplus : IsPathConnected {v : V | Q v = 1})
    (hminus : IsPathConnected {v : V | Q v = -1}) (s : List ℝ)
    (hs : ∀ c ∈ s, c = 1 ∨ c = -1) :
    IsPathConnected (productsOfValues Q s) := by
  apply isPathConnected_productsOfValues_of_quadrics Q s
  intro c hc
  rcases hs c hc with rfl | rfl
  · exact hplus
  · exact hminus

private theorem productsOfValues_subset_spinGroup (s : List ℝ)
    (hs : ∀ c ∈ s, c = 1 ∨ c = -1) (hEven : Even s.length) (hprod : s.prod = 1) :
    productsOfValues Q s ⊆ spinGroup Q := by
  rintro x ⟨l, rfl, rfl⟩
  apply vector_product_mem_spinGroup Q l _ (by simpa only [List.length_map] using hEven) hprod
  intro v hv
  rcases hs (Q v) (List.mem_map_of_mem hv) with h | h <;> simp [h]

private theorem reference_product_eq_one_or_neg_one
    (a b : V) (ha : Q a = 1) (hb : Q b = -1) (hab : Q.IsOrtho a b)
    (l : List V) (hl : ∀ v ∈ l, v = a ∨ v = b)
    (he : Even l.length) (hn : (l.map Q).prod = 1) :
    (l.map (ι Q)).prod = 1 ∨ (l.map (ι Q)).prod = -1 := by
  let R := ι Q a * ι Q b
  have hpa : ι Q a * ι Q a = 1 := by rw [ι_sq_scalar, ha, map_one]
  have hpb : ι Q b * ι Q b = -1 := by rw [ι_sq_scalar, hb, map_neg, map_one]
  have hba : ι Q b * ι Q a = -R := by
    rw [ι_mul_ι_comm_of_isOrtho hab.symm]
  have hRR : R * R = 1 := by
    change (ι Q a * ι Q b) * (ι Q a * ι Q b) = 1
    rw [← mul_assoc, mul_assoc (ι Q a) (ι Q b) (ι Q a), hba, mul_neg, neg_mul,
      ← mul_assoc, hpa, one_mul, hpb, neg_neg]
  have hpair (x y : V) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) :
      (Q x * Q y = 1 ∧ (ι Q x * ι Q y = 1 ∨ ι Q x * ι Q y = -1)) ∨
      (Q x * Q y = -1 ∧ (ι Q x * ι Q y = R ∨ ι Q x * ι Q y = -R)) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl ⟨by simp [ha], Or.inl hpa⟩
    · exact Or.inr ⟨by simp [ha, hb], Or.inl rfl⟩
    · exact Or.inr ⟨by simp [ha, hb], Or.inr hba⟩
    · exact Or.inl ⟨by simp [hb], Or.inr hpb⟩
  have hform (s : List V) (hs : ∀ v ∈ s, v = a ∨ v = b) (heven : Even s.length) :
      ((s.map Q).prod = 1 ∧ ((s.map (ι Q)).prod = 1 ∨ (s.map (ι Q)).prod = -1)) ∨
      ((s.map Q).prod = -1 ∧ ((s.map (ι Q)).prod = R ∨ (s.map (ι Q)).prod = -R)) := by
    induction s using List.twoStepInduction with
    | nil => simp
    | singleton v => simp at heven
    | cons_cons x y s ih _ =>
      have hs' (v : V) (hv : v ∈ s) := hs v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
      have he' : Even s.length := by
        simpa only [List.length_cons, Nat.even_add, Nat.not_even_one, iff_false, not_not] using heven
      have hx := hs x List.mem_cons_self
      have hy := hs y (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hpair x y hx hy with ⟨hq, hp | hp⟩ | ⟨hq, hp | hp⟩ <;>
        rcases ih hs' he' with ⟨hd, hv | hv⟩ | ⟨hd, hv | hv⟩ <;>
        simp only [List.map_cons, List.prod_cons, ← mul_assoc, hq, hp, hd, hv, one_mul, mul_one,
          neg_mul, mul_neg, hRR, neg_neg] <;> simp
  rcases hform l hl he with h | h
  · exact h.2
  · linarith [h.1, hn]

/-- If both unit quadrics are path connected and an orthogonal positive
and negative unit pair exists, then the real Spin group is path connected.

Blueprint: classical_and_exceptional_groups.spin_path_connected
-/
theorem pathConnectedSpace_spinGroup_of_unit_quadrics
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    (hplus : IsPathConnected {v : V | Q v = 1})
    (hminus : IsPathConnected {v : V | Q v = -1})
    (a b : V) (ha : Q a = 1) (hb : Q b = -1) (hab : Q.IsOrtho a b) :
    PathConnectedSpace (spinGroup Q) := by
  have : FiniteDimensional ℝ (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  have : IsTopologicalRing (CliffordAlgebra Q) :=
    IsModuleTopology.isTopologicalRing ℝ (CliffordAlgebra Q)
  let A := CliffordAlgebra Q
  let G : Set A := spinGroup Q
  apply isPathConnected_iff_pathConnectedSpace.mp
  have hpa : ι Q a * ι Q a = 1 := by rw [ι_sq_scalar, ha, map_one]
  have h11 : ∀ c : ℝ, c ∈ [1, 1] → c = 1 ∨ c = -1 := by simp
  have hminusOne : JoinedIn G (1 : A) (-1) := by
    apply JoinedIn.mono _ (productsOfValues_subset_spinGroup Q [1, 1] h11 (by decide) (by simp))
    apply (isPathConnected_productsOfValues Q hplus hminus [1, 1] h11).joinedIn
    · exact ⟨[a, a], by simp [ha], by simpa using hpa.symm⟩
    · exact ⟨[-a, a], by simp [ha], by simp [hpa, neg_mul]⟩
  refine ⟨1, (spinGroup Q).one_mem, ?_⟩
  intro x hx
  obtain ⟨l, hl, he, hn, hxl⟩ := exists_normalized_vector_product_of_spinGroup Q ⟨x, hx⟩
  let w (v : V) := if Q v = 1 then a else b
  let m := l.map w
  have hm : m.map Q = l.map Q := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    rcases hl v hv with hv' | hv'
    · simp [w, hv', ha]
    · norm_num [w, hv', hb]
  have href (v : V) (hv : v ∈ m) : v = a ∨ v = b := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    unfold w
    split <;> simp
  let y := (m.map (ι Q)).prod
  have hs (c : ℝ) (hc : c ∈ l.map Q) : c = 1 ∨ c = -1 := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact hl v hv
  have hxy : JoinedIn G x y := by
    apply JoinedIn.mono _
      (productsOfValues_subset_spinGroup Q (l.map Q) hs
        (by simpa only [List.length_map] using he) hn)
    exact (isPathConnected_productsOfValues Q hplus hminus (l.map Q) hs).joinedIn
      x ⟨l, rfl, hxl⟩ y ⟨m, hm, rfl⟩
  rcases reference_product_eq_one_or_neg_one Q a b ha hb hab m href
      (by simpa only [m, List.length_map] using he) ((congrArg List.prod hm).trans hn) with hy | hy
  · exact (show JoinedIn G x 1 from hy ▸ hxy).symm
  · exact hminusOne.trans (show JoinedIn G x (-1) from hy ▸ hxy).symm

/-- If all normalized vectors have the same quadratic value and their
quadric is path connected, the spin group is path connected. -/
theorem pathConnectedSpace_spinGroup_of_definite_unit_quadric
    [FiniteDimensional ℝ V] [TopologicalSpace V] [IsModuleTopology ℝ V]
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)]
    (s : ℝ) (hs : s = 1 ∨ s = -1) (a : V) (ha : Q a = s)
    (hsingle : ∀ v, Q v = 1 ∨ Q v = -1 → Q v = s)
    (hquad : IsPathConnected {v : V | Q v = s}) :
    PathConnectedSpace (spinGroup Q) := by
  have : FiniteDimensional ℝ (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  have : IsTopologicalRing (CliffordAlgebra Q) :=
    IsModuleTopology.isTopologicalRing ℝ (CliffordAlgebra Q)
  let A := CliffordAlgebra Q
  let G : Set A := spinGroup Q
  have hsq : ι Q a * ι Q a = algebraMap ℝ A s := by rw [ι_sq_scalar, ha]
  have hvalues (l : List ℝ) (hl : ∀ c ∈ l, c = s) :
      IsPathConnected (productsOfValues Q l) :=
    isPathConnected_productsOfValues_of_quadrics Q l (fun c hc ↦ hl c hc ▸ hquad)
  have hpair : IsPathConnected (productsOfValues Q [s, s]) :=
    hvalues _ (by simp)
  have hpairSpin : productsOfValues Q [s, s] ⊆ G := by
    rcases hs with rfl | rfl <;>
      exact productsOfValues_subset_spinGroup Q _ (by simp) (by decide) (by norm_num)
  have hminus : JoinedIn G (1 : A) (-1) := by
    apply JoinedIn.mono _ hpairSpin
    rcases hs with rfl | rfl
    · exact hpair.joinedIn (1 : A)
        ⟨[a, a], by simp [ha], by simpa using hsq.symm⟩ (-1 : A)
        ⟨[-a, a], by simp [ha], by simp [hsq, neg_mul]⟩
    · exact hpair.joinedIn (1 : A)
        ⟨[-a, a], by simp [ha], by simp [hsq, neg_mul]⟩ (-1 : A)
        ⟨[a, a], by simp [ha], by simpa using hsq.symm⟩
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine ⟨1, (spinGroup Q).one_mem, ?_⟩
  intro x hx
  obtain ⟨l, hl, he, hn, hxl⟩ := exists_normalized_vector_product_of_spinGroup Q ⟨x, hx⟩
  let m := List.replicate l.length a
  have hvals : l.map Q = m.map Q := by
    rw [List.map_replicate, ha]
    clear he hn hxl
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ,
        hsingle v (hl v List.mem_cons_self)]
      exact congrArg (List.cons s) (ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)))
  let y := (m.map (ι Q)).prod
  have hjoined : JoinedIn G x y := by
    have hval (c : ℝ) (hc : c ∈ l.map Q) : c = s := by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      exact hsingle v (hl v hv)
    exact ((hvalues _ hval).joinedIn x ⟨l, rfl, hxl⟩ y ⟨m, hvals.symm, rfl⟩).mono
      (productsOfValues_subset_spinGroup Q (l.map Q) (fun c hc ↦ hval c hc ▸ hs)
        (by simpa only [List.length_map] using he) hn)
  have hy : y = 1 ∨ y = -1 := by
    obtain ⟨j, hj⟩ := he
    dsimp [y, m]
    rw [List.map_replicate, List.prod_replicate, hj, ← two_mul, pow_mul, pow_two, hsq, ← map_pow]
    rcases hs with rfl | rfl
    · simp
    · rcases Nat.even_or_odd j with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
  rcases hy with hy | hy
  · exact (show JoinedIn G x 1 from hy ▸ hjoined).symm
  · exact hminus.trans (show JoinedIn G x (-1) from hy ▸ hjoined).symm

section Split

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem sum_sq_single {K : Type*} [Fintype K] [DecidableEq K] (k : K) :
    ∑ k', ((Pi.single k 1 : K → ℝ) k') ^ 2 = 1 := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [Pi.single_eq_of_ne hk']
  · simp

/-- The spin group of a real definite coordinate form is path
connected when the coordinate space has dimension at least two. -/
theorem pathConnectedSpace_definite_spinGroup (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hI : 1 < Fintype.card I)
    [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : I ↦ s)))]
    [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : I ↦ s)))] :
    PathConnectedSpace (spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : I ↦ s))) := by
  classical
  let Q := QuadraticMap.weightedSumSquares ℝ (fun _ : I ↦ s)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hQ (x : I → ℝ) : Q x = s * ∑ j, x j ^ 2 := by
    simp [Q, QuadraticMap.weightedSumSquares_apply, ← Finset.mul_sum, pow_two]
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  apply pathConnectedSpace_spinGroup_of_definite_unit_quadric Q s hs (Pi.single i 1)
  · rw [hQ, sum_sq_single i, mul_one]
  · intro x hx
    have hsum : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    rcases hs with rfl | rfl <;> rcases hx with hx | hx
    · exact hx
    · rw [hQ, one_mul] at hx
      linarith
    · rw [hQ, neg_one_mul] at hx
      linarith
    · exact hx
  · let E := EuclideanSpace ℝ I
    have hSphere : IsPathConnected (Metric.sphere (0 : E) 1) := by
      apply isPathConnected_sphere _ _ (by norm_num)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
      exact_mod_cast hI
    let f : E → (I → ℝ) := WithLp.ofLp
    have hf : Continuous f := continuous_pi (fun j ↦ PiLp.continuous_apply 2 _ j)
    have himage : f '' Metric.sphere (0 : E) 1 = {v : I → ℝ | Q v = s} := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        change Q (f x) = s
        rw [hQ, ← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp hx]
        ring
      · intro hv
        let x : E := WithLp.toLp 2 v
        refine ⟨x, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
        have he : s * (∑ j, v j ^ 2) = s * 1 := by simpa [hQ] using hv
        have hnorm : ‖x‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact mul_left_cancel₀ hs₀ he
        nlinarith [norm_nonneg x]
    rw [← himage]
    exact hSphere.image hf

local notation "q" =>
  QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : I ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))

/-- The Spin group of the signed diagonal form is path connected when
each sign occurs at least twice.

Blueprint: classical_and_exceptional_groups.spin_path_connected
-/
theorem pathConnectedSpace_split_spinGroup
    (hI : 1 < Fintype.card I) (hJ : 1 < Fintype.card J)
    [TopologicalSpace (CliffordAlgebra q)] [IsModuleTopology ℝ (CliffordAlgebra q)] :
    PathConnectedSpace (spinGroup q) := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let a : I ⊕ J → ℝ := Pi.single (Sum.inl i) 1
  let b : I ⊕ J → ℝ := Pi.single (Sum.inr j) 1
  have haI (i' : I) : a (Sum.inl i') = (Pi.single i 1 : I → ℝ) i' := by
    simp [a, Pi.single_apply]
  have haJ (j' : J) : a (Sum.inr j') = 0 := by simp [a]
  have hbI (i' : I) : b (Sum.inl i') = 0 := by simp [b]
  have hbJ (j' : J) : b (Sum.inr j') = (Pi.single j 1 : J → ℝ) j' := by
    simp [b, Pi.single_apply]
  have ha : q a = 1 := by
    rw [signatureQuadric_apply]
    simp [haI, haJ, sum_sq_single i]
  have hb : q b = -1 := by
    rw [signatureQuadric_apply]
    simp [hbI, hbJ, sum_sq_single j]
  have hab : QuadraticMap.IsOrtho q a b := by
    change q (a + b) = q a + q b
    rw [signatureQuadric_apply, ha, hb]
    simp [haI, haJ, hbI, hbJ, sum_sq_single i, sum_sq_single j]
  exact pathConnectedSpace_spinGroup_of_unit_quadrics q
    (isPathConnected_positive_unit_quadric hI) (isPathConnected_negative_unit_quadric hJ)
    a b ha hb hab

end Split

end Langlands.ClassicalAndExceptionalGroups
