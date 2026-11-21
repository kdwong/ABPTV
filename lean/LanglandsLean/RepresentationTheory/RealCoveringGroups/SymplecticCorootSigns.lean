import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExceptionalCorootParity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCenter

/-!
# Evaluation of symplectic diagonal coroots at minus one

The two blocks of the standard diagonal torus are inverse to one another.
After evaluation at minus one they are the same sign matrix.
-/

open Matrix

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def corootSignBlock (x : ι → ℤ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (((-1 : ℝˣ) ^ x i : ℝˣ) : ℝ))

private theorem neg_one_units_pow_two : (-1 : ℝˣ) ^ (2 : ℕ) = 1 := by
  apply Units.ext
  norm_num [pow_two]

private theorem corootSignBlock_mul_self (x : ι → ℤ) :
    corootSignBlock x * corootSignBlock x = 1 := by
  have h : (-1 : ℝˣ) ^ (2 : ℤ) = 1 := neg_one_units_pow_two
  rw [corootSignBlock, diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change (((-1 : ℝˣ) ^ x i : ℝˣ) : ℝ) * (((-1 : ℝˣ) ^ x i : ℝˣ) : ℝ) = 1
  rw [← Units.val_mul, ← zpow_add, ← two_mul, zpow_mul, h, one_zpow]
  rfl

/-- Evaluation of the standard symplectic diagonal cocharacters at minus one.

Blueprint: unitary_shimura.symplectic_center
-/
def symplecticCorootSigns : Multiplicative (ι → ℤ) →* symplecticGroup ι ℝ where
  toFun x := ⟨fromBlocks (corootSignBlock x.toAdd) 0 0 (corootSignBlock x.toAdd), by
    have ht : (corootSignBlock x.toAdd)ᵀ = corootSignBlock x.toAdd := by simp [corootSignBlock]
    rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [ht, corootSignBlock_mul_self]⟩
  map_one' := Subtype.ext (by simp [corootSignBlock, fromBlocks_one])
  map_mul' x y := by
    apply Subtype.ext
    have h : corootSignBlock (x * y).toAdd = corootSignBlock x.toAdd * corootSignBlock y.toAdd := by
      rw [corootSignBlock, corootSignBlock, corootSignBlock, diagonal_mul_diagonal]
      congr 1
      funext i
      change (((-1 : ℝˣ) ^ (x.toAdd i + y.toAdd i) : ℝˣ) : ℝ) =
        (((-1 : ℝˣ) ^ x.toAdd i : ℝˣ) : ℝ) * (((-1 : ℝˣ) ^ y.toAdd i : ℝˣ) : ℝ)
      rw [zpow_add, Units.val_mul]
    change fromBlocks (corootSignBlock (x * y).toAdd) 0 0 (corootSignBlock (x * y).toAdd) =
      fromBlocks (corootSignBlock x.toAdd) 0 0 (corootSignBlock x.toAdd) *
      fromBlocks (corootSignBlock y.toAdd) 0 0 (corootSignBlock y.toAdd)
    rw [fromBlocks_multiply, h]
    simp

/-- The kernel of evaluation at minus one consists of the even tuples.

Blueprint: unitary_shimura.symplectic_center
-/
theorem symplecticCorootSigns_eq_one_iff (x : ι → ℤ) :
    symplecticCorootSigns (Multiplicative.ofAdd x) = 1 ↔ ∀ i, Even (x i) := by
  have hn : (-1 : ℝˣ) ≠ 1 := by
    intro h
    have h' : (-1 : ℝ) = 1 := congrArg Units.val h
    norm_num at h'
  have ho : orderOf (-1 : ℝˣ) = 2 := orderOf_eq_prime neg_one_units_pow_two hn
  have hsign (n : ℤ) : (-1 : ℝˣ) ^ n = 1 ↔ Even n := by
    rw [← orderOf_dvd_iff_zpow_eq_one, ho, even_iff_two_dvd]
    rfl
  constructor
  · intro h i
    have he := congrArg (fun g : symplecticGroup ι ℝ ↦ g.val (Sum.inl i) (Sum.inl i)) h
    change corootSignBlock x i i = (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (Sum.inl i) (Sum.inl i) at he
    apply (hsign (x i)).mp
    apply Units.ext
    simpa [corootSignBlock] using he
  · intro h
    have hb : corootSignBlock x = 1 := by
      unfold corootSignBlock
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      exact congrArg Units.val ((hsign (x i)).mpr (h i))
    apply Subtype.ext
    change fromBlocks (corootSignBlock x) 0 0 (corootSignBlock x) = 1
    rw [hb, fromBlocks_one]

/-- The all-ones cocharacter tuple evaluates to the negative identity.

Blueprint: unitary_shimura.symplectic_center
-/
theorem symplecticCorootSigns_allOnes :
    ((symplecticCorootSigns (Multiplicative.ofAdd (fun _ : ι ↦ (1 : ℤ))) :
      symplecticGroup ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = -1 := by
  change fromBlocks (corootSignBlock (fun _ : ι ↦ (1 : ℤ))) 0 0
    (corootSignBlock (fun _ : ι ↦ (1 : ℤ))) = -1
  have h : corootSignBlock (fun _ : ι ↦ (1 : ℤ)) = -1 := by
    simp [corootSignBlock, ← Matrix.diagonal_neg, ← Matrix.diagonal_one]
  rw [h]
  simpa only [fromBlocks_one, neg_zero] using
    (Matrix.fromBlocks_neg (1 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ)
      (0 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)).symm

/-- For positive even rank, the evaluations of the standard coroots of the
short roots generate a subgroup containing the center of the real symplectic
group.

Blueprint: unitary_shimura.symplectic_center
-/
theorem center_le_closure_symplectic_shortRoot_corootSigns
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hrank : Even (Fintype.card ι)) :
    Subgroup.center (symplecticGroup ι ℝ) ≤ Subgroup.closure
      (symplecticCorootSigns '' {x : Multiplicative (ι → ℤ) | ∃ i j, i ≠ j ∧
        (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨
          x.toAdd = Pi.single i 1 + Pi.single j 1)}) := by
  let S : Set (ι → ℤ) := {x | ∃ i j, i ≠ j ∧
    (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
  obtain ⟨_, hOne, _⟩ := natCard_typeC_parity_quotient i₀ i₁ hne hrank
  have hm : symplecticCorootSigns (Multiplicative.ofAdd (fun _ : ι ↦ (1 : ℤ))) ∈
      ((AddSubgroup.closure S).toSubgroup).map symplecticCorootSigns :=
    ⟨Multiplicative.ofAdd (fun _ ↦ 1), hOne, rfl⟩
  rw [AddSubgroup.toSubgroup_closure, MonoidHom.map_closure] at hm
  intro g hg
  rcases (mem_center_realSymplecticGroup_iff i₀ g).mp hg with h | h
  · have he : g = 1 := Subtype.ext h
    rw [he]
    exact Subgroup.one_mem _
  · have he : g = symplecticCorootSigns (Multiplicative.ofAdd (fun _ : ι ↦ (1 : ℤ))) :=
      Subtype.ext (h.trans symplecticCorootSigns_allOnes.symm)
    exact he.symm ▸ hm

/-- In the actual subgroup of diagonal sign matrices, the images of the
coroots of the short roots generate a subgroup of index two in even rank.

Blueprint: unitary_shimura.symplectic_center
-/
theorem index_symplectic_shortRoot_corootSigns
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hrank : Even (Fintype.card ι)) :
    let q := (symplecticCorootSigns (ι := ι)).rangeRestrict
    (Subgroup.closure (q '' {x : Multiplicative (ι → ℤ) | ∃ i j, i ≠ j ∧
      (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨
        x.toAdd = Pi.single i 1 + Pi.single j 1)})).index = 2 := by
  dsimp only
  let q := (symplecticCorootSigns (ι := ι)).rangeRestrict
  let S : Set (ι → ℤ) := {x | ∃ i j, i ≠ j ∧
    (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
  obtain ⟨hH, _, hCard⟩ := natCard_typeC_parity_quotient i₀ i₁ hne hrank
  have hk : q.ker ≤ (AddSubgroup.closure S).toSubgroup := by
    intro x hx
    have h : symplecticCorootSigns (Multiplicative.ofAdd x.toAdd) = 1 :=
      congrArg Subtype.val (show q x = 1 from hx)
    have he := (symplecticCorootSigns_eq_one_iff x.toAdd).mp h
    apply (hH x.toAdd).mpr
    rw [even_iff_two_dvd]
    exact Finset.dvd_sum fun i _ ↦ (even_iff_two_dvd.mp (he i))
  change (Subgroup.closure (q '' (Multiplicative.toAdd ⁻¹' S))).index = 2
  rw [← MonoidHom.map_closure, ← AddSubgroup.toSubgroup_closure,
    Subgroup.index_map_eq _ (MonoidHom.rangeRestrict_surjective _) hk, AddSubgroup.index_toSubgroup]
  exact hCard

/-- In odd rank, the nonidentity global central sign is outside the subgroup
generated by the evaluations of the short coroots.

Blueprint: unitary_shimura.symplectic_center
-/
theorem symplectic_allOnes_not_mem_closure_shortRoot_corootSigns
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hrank : Odd (Fintype.card ι)) :
    symplecticCorootSigns (Multiplicative.ofAdd (fun _ : ι ↦ (1 : ℤ))) ∉
      Subgroup.closure
        (symplecticCorootSigns '' {x : Multiplicative (ι → ℤ) | ∃ i j, i ≠ j ∧
          (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨
            x.toAdd = Pi.single i 1 + Pi.single j 1)}) := by
  let S : Set (ι → ℤ) := {x | ∃ i j, i ≠ j ∧
    (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
  let u : Multiplicative (ι → ℤ) := Multiplicative.ofAdd (fun _ ↦ 1)
  obtain ⟨hH, _⟩ := typeC_shortCoroot_closure_eq_evenSum i₀ i₁ hne
  intro hu
  change symplecticCorootSigns u ∈ Subgroup.closure
    (symplecticCorootSigns '' (Multiplicative.toAdd ⁻¹' S)) at hu
  rw [← MonoidHom.map_closure, ← AddSubgroup.toSubgroup_closure] at hu
  obtain ⟨x, hx, hxu⟩ := hu
  have hker : symplecticCorootSigns (x / u) = 1 := by rw [map_div, hxu, div_self']
  have hcoords : ∀ i : ι, Even (x.toAdd i - 1) :=
    (symplecticCorootSigns_eq_one_iff (x / u).toAdd).mp hker
  have hsum : Even (∑ i : ι, (x.toAdd i - 1)) := by
    rw [even_iff_two_dvd]
    exact Finset.dvd_sum fun i _ ↦ (even_iff_two_dvd.mp (hcoords i))
  have hxsum : Even (∑ i : ι, x.toAdd i) := (hH _).mp hx
  have heven : Even (Fintype.card ι : ℤ) := by
    simpa [Finset.sum_sub_distrib] using hxsum.sub hsum
  exact (Int.not_even_iff_odd.mpr (by exact_mod_cast hrank)) heven



end Langlands.RealCoveringGroups
